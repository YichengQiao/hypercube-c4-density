"""Reverse check: labeled Q4 truth tables and two Q2 marginal tables, no Harper input."""
from collections import defaultdict, Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import argparse
import json
import time

HERE=Path(__file__).resolve().parent
def run():
    t=time.process_time()
    ideal=[[] for _ in range(17)]
    for word in range(65536):
        good=True
        for i in range(4):
            hi=sum(1<<x for x in range(16) if x>>i&1)
            if ((word&hi)>>(1<<i)) & ~word:
                good=False;break
        if good:
            vec=tuple(sum((word>>x)&1 for x in range(16) if x>>i&1) for i in range(4))
            ideal[word.bit_count()].append((word,vec))
    assert sum(map(len,ideal))==168
    maxones=[max(sum(vec) for _,vec in row) for row in ideal]
    def tables(n):
        ans=defaultdict(list)
        for a,b,c in product(range(17),repeat=3):
            d=n-a-b-c
            if 0<=d<=16:ans[c+d,b+d].append((a,b,c,d))
        return ans
    tabs={n:tables(n) for n in (15,20,25)}
    faces=[]
    for i in range(7):
        for j in range(i):
            for a,b in product((0,1),repeat=2):
                points=[x for x in range(128) if x>>i&1==a and x>>j&1==b]
                edges=[(x,x^(1<<d)) for x in points for d in range(7) if d not in (i,j) and not x>>d&1]
                faces.append((points,edges))
    counts=Counter()
    def scan(v):
        # A necessary test for 128 selected face edges is at least four missing heavy ones.
        for axes in (3,5,6):
            buckets=[sum(v[p] for p in range(8) if p&axes==pat) for pat in range(8) if not pat&~axes]
            if min(buckets)<4:return
        if sum(maxones[n] for n in v)<60:return
        counts['occupancy_vectors']+=1
        order=sorted(range(8),key=lambda j:-len(ideal[v[j]]))
        def group(positions):
            out=defaultdict(list)
            for choices in product(*(ideal[v[j]] for j in positions)):
                key=tuple(map(sum,zip(*(z[1] for z in choices))))
                out[key].append([p[0] for p in choices])
            return out
        a,b=order[::2],order[1::2]
        right=group(b)
        for key,ls in group(a).items():
            for lhs,rhs in product(ls,right.get(tuple(15-d for d in key),())):
                words=[0]*8
                for j,w in zip(a+b,lhs+rhs):words[j]=w
                counts['physical_heavy_masks']+=1
                if all(sum(1-((words[x>>4]>>(x&15))&1) for x in ps)
                       + len(es) + sum((words[x>>4]>>(x&15))&1 or (words[y>>4]>>(y&15))&1
                                      for x,y in es)>=128 for ps,es in faces):
                    counts['feasible']+=1
    for A,B,C in combinations_with_replacement((15,20),3):
        for (b,c),half1 in tabs[40-A].items():
            for lo,hi in product(half1,tabs[A].get((B-b,C-c),())):
                scan(lo+hi)
    assert counts['feasible']==0
    return dict(counts),round(time.process_time()-t,5)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true')
    args=ap.parse_args();r,t=run();p=HERE/'audit.json'
    if args.record:p.write_text(json.dumps({'checked':r,'cpu_seconds':t},indent=2)+'\n')
    else:assert r==json.loads(p.read_bytes())['checked']
    print(r,t)

