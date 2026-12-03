"""All actual maximum far six-cubes in the compatible matching strata."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from run import P,read_near,atlas,word,getcpu,frame,join6,check,compose,packing
from functools import lru_cache

def remaining(row,fs):
    (a,b),near=read_near(row);f,g=fs;n0=a&f;n1=b&g;n2=f&g;nbr=[n0,n1,n2]
    @lru_cache(None)
    def capacity(i,ban):
        graph={e for e in nbr[i] if not((ban>>e[0]|ban>>e[1])&1)}
        s,matching=packing(graph,6);mask=sum(1<<x for x in s)&~ban
        assert mask.bit_count()+len(matching)==64-ban.bit_count()
        return mask
    nodes=0
    def dfs(ban):
        nonlocal nodes
        nodes+=1;S=[capacity(i,b) for i,b in enumerate(ban)]
        if S[0].bit_count()+S[1].bit_count()<85 or S[2].bit_count()<36:return None
        bad=S[0]&S[1]&S[2]&~row[2]
        if not bad:
            sites=lambda w:[x for x in range(64) if w>>x&1]
            far=join6(f,g,set(sites(S[2])[:36]))
            cross=set((sites(S[0])+[64+x for x in sites(S[1])])[:85])
            actual=compose(near,far,cross);res=check(actual,8)
            assert res["count"]==683 and sorted(res["direction"])==[85]*7+[88] and res["squares"][-1]==0
            return sorted(actual)
        bit=bad&-bad
        for i in range(3):
            bans=ban.copy();bans[i]|=bit
            solution=dfs(bans)
            if solution is not None:return solution
        return None
    return dfs([0]*3),nodes

def bank(g):
    ans=[0]*6
    for x,y in g:ans[(x^y).bit_length()-1]|=1<<(x if x.bit_count()%2==0 else y)
    return ans
def main():
    cpu=getcpu();timer=time.monotonic()
    data=json.loads((P/"search.json").read_bytes())["checked"]
    table=gzip.decompress((P/"profile-minima.txt.gz").read_bytes())
    assert hashlib.sha256(table).hexdigest()==data["table_sha256"]
    strata=[{} for _ in data["cases"]]
    for z in table.decode().splitlines():
        tag,*v=z.split()
        if tag=="T":
            i,*v=map(int,v);strata[i][tuple(v[:6])]=[v[6],v[13]]
    lines=[]
    for case,table in zip(data["cases"],strata):
        if case["trim"]:continue
        row=case["source"];(a,b),g=read_near(row);p=[sum(v-u==(1<<i) for u,v in g) for i in range(6)]
        pairs=[(u,tuple(85-x-y for x,y in zip(u,p))) for u in table]
        pairs=[(u,v,table[u][0],table[v][1]) for u,v in pairs if v in table and table[u][0]+table[v][1]<=43]
        lines.append([case["id"],row[2],*bank(a),*bank(b),len(pairs)])
        lines.extend([*u,*v,m,n] for u,v,m,n in pairs)
    old=P.parents[1]/"phase64/census/atlas132.json.gz";raw=old.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==data["input_sha256"]
    atlasrows=json.loads(gzip.decompress(raw))["graphs"]
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);(t/"near").write_text("".join(" ".join(map(str,ln))+"\n" for ln in lines))
        (t/"atlas").write_text("".join(f"{i} "+" ".join(map(str,word(atlas(r),6)))+"\n" for i,r in enumerate(atlasrows)))
        subprocess.run(["g++","-std=c++20","-O3",str(P/"joint.cpp"),"-o",str(t/"j")],check=True)
        subprocess.run([str(t/"j"),str(t/"atlas"),str(t/"near"),str(t/"out")],check=True)
        res=(t/"out").read_text().splitlines()
    final=[];primary=[]
    for ln in res:
        if ln.startswith("B "):primary.append(ln);continue
        tag,idx,*z=ln.split();idx=int(idx);assert tag=="R";vals=list(map(int,z));fs=[frame(vals[:6]),frame(vals[6:])]
        ans,nodes=remaining(data["cases"][idx]["source"],fs)
        if ans is not None:
            (P/"found-683.edges").write_text("".join(f"{x} {y}\n" for x,y in ans))
            raise RuntimeError("physical 683-edge square-free graph discovered")
        final.append([idx,nodes,*vals])
    out=dict(boards=primary,residual=final)
    f=P/"joint.json";usage=dict(cpu_seconds=round(getcpu()-cpu,4),wall_seconds=round(time.monotonic()-timer,4))
    if "--record" in sys.argv:f.write_text(json.dumps(dict(checked=out,usage=usage),indent=1)+"\n")
    else:assert json.loads(f.read_bytes())["checked"]==out
    print(primary,len(final),"full-search nodes",sum(x[1] for x in final),usage)
if __name__=="__main__":main()
