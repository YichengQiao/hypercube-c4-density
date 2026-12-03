"""Find sparse-hole seven-cubes; check every compatible placement of a maximum far sheet."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import random
import resource
import subprocess
import sys
import tempfile
import time
from collections import Counter

P=Path(__file__).resolve().parent
PREV=P.parents[1]/"phase67/construction"
sys.path.insert(0,str(PREV))
from verify import check,compose,packing,fill

def read_near(row):
    h,target,H,signs,U,ties=row
    assert H.bit_count()==h and U&H==signs
    sheets=[set(),set()]
    for d in range(6):
        for x in range(64):
            y=x^(1<<d)
            if x>=y:continue
            positive=(((x&((1<<d)-1)).bit_count()+(U>>x&1)+(U>>y&1))%2==0)
            if positive:sheets[0].add((x,y))
            if positive^((H>>x&1)==(H>>y&1)):sheets[1].add((x,y))
    vert={x for x in range(64) if not H>>x&1}
    g=join6(*sheets,vert)
    assert len(g)==256-h+target and check(g,7)["squares"][4]==0
    return sheets,g
def join6(a,b,z):
    return a|{(x+64,y+64) for x,y in b}|{(x,x+64) for x in z}
def word(g,n):
    w=bytearray(1<<n)
    for x,y in g:w[x]|=x^y;w[y]|=x^y
    return w
def atlas(row):
    return {(x,x+(1<<i)) for i,w in enumerate(row[:6]) for x in range(64)
            if not x>>i&1 and w>>((x% (1<<i))+((x>>(i+1))<<i))&1}
def frame(words):
    g=set()
    for i,w in enumerate(words):
        while w:
            x=(w&-w).bit_length()-1;w&=w-1
            assert x.bit_count()%2==0;g.add(tuple(sorted((x,x^(1<<i)))))
    return g
def getcpu():
    q=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+q.ru_utime+q.ru_stime
def encode(g):return sorted([list(e) for e in g])

def model(row,tab,quota):
    (an,bn),near=read_near(row);c=check(near,7)["direction"]
    pairs=[]
    for u,a in tab.items():
        for v,b in tab.items():
            ds=[i for i in range(6) for _ in range(max(0,u[i]+v[i]+c[i]-85))]
            if len(ds)==row[1]-54 and all(u[i]+v[i]+c[i]>=85 for i in range(6)):
                pairs.append((a[0][0]+b[1][0],u,v,ds))
    minimum=min(x[0] for x in pairs);rec=None;covered=0;reached=0
    # Keep one attaining sheet per stratum, then rank a small set of candidate pairs
    # to obtain an actual whole graph. Global exclusion below only uses 'minimum'.
    for val,u,v,ds in sorted(pairs)[:quota]:
        far0=frame(tab[u][0][1:]);far1=frame(tab[v][1][1:]);covered+=1
        independent,m=packing(far0&far1,6)
        if len(independent)<36:continue
        far=join6(far0,far1,set(sorted(independent)[:36]));n=set(near)
        for d in ds:
            possible=sorted((x,y) for x,y in n if y-x==1<<d)
            edge=next((e for e in possible if e in far),possible[0]);n.remove(edge)
        assert len(n)==298 and len(far)==300
        spots,mat=packing(n&far,7);reached+=1
        if rec is None or len(mat)<rec["matching"]:
            w=compose(n,far,spots);a=compose(n,far,fill(n&far,spots))
            assert check(w,8)["squares"][-1]==0 and sorted(check(a,8)["direction"])==[85]*7+[88]
            rec=dict(matching=len(mat),near=encode(n),far=encode(far),edges=encode(w),
                     A=encode(a),selected_profiles=[u,v],before_trim=val)
    return minimum,len(pairs),covered,reached,rec

def main():
    ap=argparse.ArgumentParser();ap.add_argument("--record",action="store_true");a=ap.parse_args()
    timer=time.monotonic();cpu=getcpu()
    path=P.parents[1]/"phase64/census/atlas132.json.gz"
    raw=path.read_bytes();rows=json.loads(gzip.decompress(raw))["graphs"]
    assert len(rows)==122
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        for f in ("gauges","far"):
            subprocess.run(["g++","-std=c++20","-O3",str(P/(f+".cpp")),"-o",str(t/f)],check=True)
        generator=subprocess.check_output([str(t/"gauges"),"400","4000",str(t/"spins")],text=True)
        selected=[];profiles=Counter();candidates=Counter()
        for ln in (t/"spins").read_text().splitlines():
            r=list(map(int,ln.split()))
            if r[0]!=12 or r[1] not in (54,56):continue
            sh,ng=read_near(r);p=tuple(sorted(check(ng,7)["direction"][:6]))
            candidates[r[1]]+=1
            if profiles[r[1],p]>=2:continue
            profiles[r[1],p]+=1;selected.append(r)
        q=lambda g:" ".join(map(str,word(g,6)))
        (t/"atlas").write_text("".join(f"{i} {q(atlas(r))}\n" for i,r in enumerate(rows)))
        txt=[]
        for i,r in enumerate(selected):
            ss,_=read_near(r);txt.append(f"{i} {r[1]-54} {q(ss[0])} {q(ss[1])}\n")
        (t/"near").write_text("".join(txt))
        c=subprocess.run([str(t/"far"),str(t/"atlas"),str(t/"near"),str(t/"table")],
                         text=True,capture_output=True,check=True)
        rawtable=(t/"table").read_bytes()
    tabs=[{} for _ in selected];ns={}
    for s in rawtable.decode().splitlines():
        tag,*z=s.split();i,*v=map(int,z)
        if tag=="N":ns[i]=v
        else:
            assert tag=="T";tabs[i][tuple(v[:6])]=[v[6:13],v[13:20]]
    physical=None;rec=[]
    for i,(t,r) in enumerate(zip(tabs,selected)):
        floor,npairs,checked,eligible,g=model(r,t,15)
        assert ns[i]==[r[1]-54,floor,len(t),npairs]
        rec.append(dict(id=i,source=r,trim=ns[i][0],raw_min=floor,lower_matching=floor-ns[i][0],
          stratum_pairs=npairs,actual_far_tested=checked,far_with_36=eligible,best_matching=None if g is None else g["matching"]))
        if g is not None and (physical is None or g["matching"]<physical["matching"]):physical=dict(id=i,**g)
    data=dict(input_sha256=hashlib.sha256(raw).hexdigest(),table_sha256=hashlib.sha256(rawtable).hexdigest(),
              generator=generator.splitlines(),candidates=sorted(candidates.items()),geometry=c.stderr.strip(),cases=rec)
    data=json.loads(json.dumps(data))
    fp=P/"search.json"; ff=P/"profile-minima.txt.gz"
    wg=P/"witness.json"
    if a.record:
        fp.write_text(json.dumps(dict(checked=data,cpu_seconds=round(getcpu()-cpu,3),wall_seconds=round(time.monotonic()-timer,3),
          peak_individual_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),indent=1)+"\n")
        ff.write_bytes(gzip.compress(rawtable,mtime=0))
        if physical is not None:wg.write_text(json.dumps(physical,separators=(",",":"))+"\n")
    else:
        assert data==json.loads(fp.read_bytes())["checked"]
        assert rawtable==gzip.decompress(ff.read_bytes())
        if physical is not None:assert json.loads(json.dumps(physical))==json.loads(wg.read_bytes())
    print(c.stderr.strip(),"cases",[(s["id"],s["trim"],s["lower_matching"],s["best_matching"]) for s in rec],
          "best",None if physical is None else (physical["id"],physical["matching"]),"CPU",round(getcpu()-cpu,3))
if __name__=="__main__":main()
