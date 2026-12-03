"""Entire all-odd near-facet population for one twelve-hole orbit, arbitrary far facet."""
import gzip
import hashlib
import json
from itertools import permutations
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from collections import Counter
from run import P,read_near,word,atlas,getcpu,frame
from joint import bank,remaining

H=284011366715392

def family():
    active=[i for i in range(64) if H>>i&1];outside=sorted(set(range(64))-set(active))
    neighbors=[[(j,(-1)**((x&((x^y)-1)).bit_count())) for j,y in enumerate(active) if (x^y).bit_count()==1] for x in outside]
    assert len(active)==12
    stabilizer=[]
    for p in permutations(range(6)):
        base=[sum((x>>j&1)<<p[j] for j in range(6)) for x in range(64)]
        for target in active:
            tr=target^base[active[0]]
            if all(H>>(base[x]^tr)&1 for x in active):stabilizer.append((base,tr))
    maps=[]
    for base,tr in stabilizer:
        for swap in (0,64):
            coords=[(base[x&63]^tr)^((x&64)^swap) for x in range(128)]
            bits=[base[x&63]|(x&64) for x in range(128)]
            maps.append((coords,bits))
    grouped={};stats=Counter();words=set()
    for neg in range(1<<11):
        obs=[sum(v*(1-2*((neg>>i)&1)) for i,v in ns) for ns in neighbors]
        val=sum(map(abs,obs));stats[val]+=1
        assert val<=54
        if val<54:continue
        pos=sum(1<<x for i,x in enumerate(active) if not neg>>i&1)
        ties=sum(1<<x for x,w in zip(outside,obs) if w==0)
        base=pos|sum(1<<x for x,w in zip(outside,obs) if w>0);free=ties
        while True:
            source=[12,54,H,pos,base|free,ties]
            ss,ng=read_near(source);g=bytes(word(ng,7));assert g not in words;words.add(g)
            variants=[]
            for indices,bits in maps:
                w=bytearray(128)
                for i,x in enumerate(indices):w[x]=bits[g[i]]
                variants.append(bytes(w))
            key=min(variants)
            if key not in grouped:grouped[key]=[source,1]
            else:grouped[key][1]+=1
            if free==0:break
            free=(free-1)&ties
    assert len(words)==512
    group=[v for k,v in sorted(grouped.items())]
    return group,dict(H=H,active=active,phase_maxima=sorted(stats.items()),stabilizer=len(stabilizer),
                      actual=len(words),classes=len(group),orbits=sorted(Counter(n for r,n in group).items()))

def main():
    start=getcpu();timer=time.monotonic();group,geometry=family()
    path=P.parents[1]/"phase64/census/atlas132.json.gz";raw=path.read_bytes()
    ad=json.loads(gzip.decompress(raw))["graphs"]
    def rows(lines):return "".join(" ".join(map(str,l))+"\n" for l in lines)
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        for exe in ("far","joint"):
            subprocess.run(["g++","-O3","-std=c++20",str(P/(exe+".cpp")),"-o",str(t/exe)],check=True)
        (t/"atlas").write_text(rows([i,*word(atlas(row),6)] for i,row in enumerate(ad)))
        rawcases=[];inputs=[]
        for i,(r,k) in enumerate(group):
            (a,b),ng=read_near(r);rawcases.append((a,b,ng));inputs.append([i,0,*word(a,6),*word(b,6)])
        (t/"cases").write_text(rows(inputs))
        proc=subprocess.run([str(t/"far"),str(t/"atlas"),str(t/"cases"),str(t/"out")],check=True,capture_output=True,text=True)
        details=(t/"out").read_bytes();tabs=[{} for _ in group];first=[]
        for ln in details.decode().splitlines():
            tag,*v=ln.split();i,*v=map(int,v)
            if tag=="T":tabs[i][tuple(v[:6])]=[v[6],v[13]]
            else:first.append(v)
        inputs=[]
        for i,(a,b,ng) in enumerate(rawcases):
            tab=tabs[i];c=[sum(y-x==1<<d for x,y in ng) for d in range(6)]
            pairs=[(u,tuple(85-z-y for z,y in zip(u,c))) for u in tab]
            pairs=[(u,v,tab[u][0],tab[v][1]) for u,v in pairs if v in tab and tab[u][0]+tab[v][1]<=43]
            inputs.append([i,H,*bank(a),*bank(b),len(pairs)])
            inputs.extend([*u,*v,m,n] for u,v,m,n in pairs)
        (t/"join-input").write_text(rows(inputs))
        subprocess.run([str(t/"joint"),str(t/"atlas"),str(t/"join-input"),str(t/"joined")],check=True)
        joined=(t/"joined").read_text().splitlines()
    boards=[];last=[];cap=[]
    for ln in joined:
        tag,i,*other=ln.split();i=int(i)
        if tag=="B":
            boards.append(ln)
            if "CAPPED" in other:cap.append(i)
            continue
        assert tag=="R";v=list(map(int,other));r=group[i][0]
        sol,n=remaining(r,[frame(v[:6]),frame(v[6:])])
        if sol is not None:
            (P/"found-683.edges").write_text("".join(f"{x} {y}\n" for x,y in sol));raise RuntimeError("683 found")
        last.append([i,n,*v])
    data=dict(geometry=geometry,atlas_sha256=hashlib.sha256(raw).hexdigest(),
              minima_sha256=hashlib.sha256(details).hexdigest(),work=proc.stderr.strip(),representatives=group,
              first=first,boards=boards,residual=last,capped=cap)
    data=json.loads(json.dumps(data))
    f=P/"orbit.json.gz"
    cost=dict(cpu_seconds=round(getcpu()-start,3),wall_seconds=round(time.monotonic()-timer,3))
    if "--record" in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=data,usage=cost),separators=(",",":")).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(f.read_bytes()))["checked"]==data
    print(geometry,proc.stderr.strip(),"capped",cap,"residual",len(last),"nodes",sum(x[1] for x in last),cost)
if __name__=="__main__":main()
