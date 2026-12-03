"""Check all deposited Q7 facets, multiplicities, freshness bits and isometry counts."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import gzip
import hashlib
import json
import sys
import time
from search import source_data
from verify import HERE

def independent_signature(w):
    degree=bytes(v.bit_count() for v in w)
    rows=[]
    for d in range(7):
        bit=1<<d
        a=sorted(degree[x] for x in range(128) if x&bit)
        b=sorted(degree[x] for x in range(128) if not x&bit)
        rows.append((sum(bool(t&bit) for t in w)//2,*sorted((bytes(a),bytes(b)))))
    return tuple(sorted(rows))

def valid(w):
    for x,v in enumerate(w):
        for i in range(7):
            a=1<<i;y=x^a
            assert not((w[y]^v)&a)
            if x<y and v&a:
                for j in range(i):
                    b=1<<j
                    if not x&b:assert not (v&w[y]&b and w[x^b]&a)
def profile(w):return tuple(sum((c>>d)&1 for c in w)//2 for d in range(7))

def main():
    t=time.process_time()
    words,_=source_data();corpus=gzip.decompress((HERE/"nested-banks.gz").read_bytes())
    assert len(corpus)%130==0
    banks=[[] for _ in range(4)];seen=[set() for _ in range(4)];ps={}
    for i in range(0,len(corpus),130):
        group,bit=corpus[i:i+2];w=corpus[i+2:i+130];valid(w)
        assert w not in seen[group];seen[group].add(w)
        v=profile(w);assert ps.setdefault(group,v)==v
        banks[group].append((w,bit,independent_signature(w)))
    wanted={tuple(sorted(p)) for p in ps.values()};old=set()
    for i in range(0,len(words),128):
        w=words[i:i+128]
        if tuple(sorted(profile(w))) in wanted:old.add(independent_signature(w))
    rows=[];placements=[]
    for h,group in enumerate(banks):
        for w,f,s in group:assert f==int(s not in old)
        rows.append([h,len(group),sum(f for _,f,_ in group),len({s for _,f,s in group if f})])
    for p in range(2):
        a,b=banks[2*p:2*p+2];ca,cb=ps[2*p],ps[2*p+1]
        perms=sum(sorted(i+j for i,j in zip(ca,q))==[85]*6+[88] for q in permutations(cb))
        aa=Counter(t[1] for t in a);bb=Counter(t[1] for t in b)
        for k in range(3):placements.append([p,k,128*perms*sum(x*y for j,x in aa.items() for l,y in bb.items() if j+l==k)])
    raw=json.loads((HERE/"search.json").read_bytes())["checked"]
    assert placements==[z[:3] for z in raw["scans"]] and raw["banks"]==[z[:3] for z in rows]
    result=dict(banks_sha256=hashlib.sha256(corpus).hexdigest(),all_old_sha256=hashlib.sha256(words).hexdigest(),
                profiles= [ps[h] for h in range(4)],old_labelled_entries=len(words)//128,banks=rows,placements=placements)
    obj=json.loads(json.dumps(result));file=HERE/"independent.json"
    if "--record" in sys.argv:file.write_text(json.dumps(dict(checked=obj,cpu_seconds=round(time.process_time()-t,4)),indent=1)+"\n")
    else:assert json.loads(file.read_bytes())["checked"]==obj
    print(rows,"wall-independent CPU",round(time.process_time()-t,4))
if __name__=="__main__":main()
