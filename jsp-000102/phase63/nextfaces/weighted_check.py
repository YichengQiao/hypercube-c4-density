"""Integer replay of the five-cube tariff refinements on the full physical frontier."""
from pathlib import Path
from collections import deque
import argparse,gzip,json,sys,time
P=Path(__file__).resolve().parent
R=P.parent/"rank2"
sys.path.insert(0,str(R))
from dual_check import Physical,local_veto,caps
def orbit_by_generators(m):
    maps=[[x^1 for x in range(32)]]
    for i in range(4):
        maps.append([x^(3<<i) if ((x>>i)^(x>>(i+1)))&1 else x for x in range(32)])
    def move(w,p):
        out=0
        while w:
            b=w&-w;out|=1<<p[b.bit_length()-1];w-=b
        return out
    queue=[m];seen={m}
    for w in queue:
        for step in maps:
            z=move(w,step)
            if z not in seen:seen.add(z);queue.append(z)
    return seen
def run(save):
    t=time.process_time();groups=json.loads((R/"count.json").read_bytes())["checked"]["classes"]
    table={s:106 for s in local_veto()};tab={d:caps(d) for d in (2,3,4)}
    for p,flag in (("tested.json",4),("both.json",3)):
        for r in json.loads((P/p).read_bytes())["checked"]["rows"]:
            if r[flag]=="NONE":
                for s in orbit_by_generators(r[0]):table[s]=min(table.get(s,112),r[1]-1)
    fr=json.loads(gzip.decompress((P/"combined-open.json.gz").read_bytes()))
    cert=json.loads(gzip.decompress((P/"weighted.json.gz").read_bytes()))["certificates"]
    source={(i,w):n for i,w,n in fr};rejected=set();models=[Physical(g) for g in groups]
    for i,w,terms,gap in cert:
        assert (i,w) in source and (i,w) not in rejected
        phys=models[i];m=int(w,16);bits=[(m>>x)&1 for x in range(32)]
        b=0;assert len({j for j,k in terms})==len(terms)
        for j,k in terms:
            assert k>0 and j>=0
            _,d,vertices=phys.rows[j]
            if d==0:value=vertices[0]
            elif d<=5:
                s=sum(bits[x]<<n for n,x in enumerate(vertices))
                value=4*(tab[d][s] if d<=4 else min(table.get(s,112),100+s.bit_count()))
            else:value=4*min(264,240+sum(bits[x] for x in vertices))
            b+=k*value
        for a,c in phys.coeff(tuple(map(tuple,terms))):
            x,y=phys.ends[a];b-=c*4*(1+max(bits[x],bits[y]))
        assert -b==gap>0;rejected.add((i,w))
    openrows=[q for q in fr if (q[0],q[1]) not in rejected]
    lab=sum(groups[i]["spaces"]*n for i,w,n in openrows)
    result=dict(input=len(fr),refuted=len(cert),remaining=len(openrows),remaining_labels=lab)
    f=P/"weighted-open.json.gz";r=P/"weighted-check.json"
    if save:
        f.write_bytes(gzip.compress(json.dumps(openrows,separators=(",",":")).encode(),mtime=0))
        r.write_text(json.dumps(dict(checked=result,cpu_s=round(time.process_time()-t,3)),indent=2)+"\n")
    else:assert json.loads(gzip.decompress(f.read_bytes()))==openrows and json.loads(r.read_bytes())["checked"]==result
    print(result,round(time.process_time()-t,3))
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--record",action="store_true");run(a.parse_args().record)
