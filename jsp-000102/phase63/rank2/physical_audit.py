"""Independent Q7-labelled spot check of the quotient charts and local direction-vector prices."""
from functools import lru_cache
from itertools import combinations,permutations
from pathlib import Path
import gzip,json,sys,time
P=Path(__file__).resolve().parent
CAP={i:tuple(map(int,r.split())) for i,r in enumerate((P.parent/'transfer/caps.txt').read_bytes().splitlines(),1)}
def masks(n,k):
    return [sum(1<<i for i in c) for c in combinations(range(n),k)]
@lru_cache(None)
def chunks(n,mask):
    return [tuple(v for v in range(1<<n) if (v&~mask)==off)
            for off in range(1<<n) if not (off&mask)]
def project(w,addresses):
    return sum(1<<i for i,v in enumerate(addresses) if (w>>v)&1)
def normalize(w):
    pts=[v for v in range(32) if w>>v&1]
    return min(sum(1<<(v^s) for v in pts) for s in range(32))
def banned():
    rows=[]
    for f in ('price10-0-12.json','price10-12-179.json'):
        rows+=json.loads((P/f).read_bytes())['rows']
    ans=set()
    for perm in permutations(range(5)):
        to=[sum(((x>>d)&1)<<k for k,d in enumerate(perm)) for x in range(32)]
        for m,n,t,r in rows:
            if r[0]=='NONE':
                pts=[to[x] for x in range(32) if m>>x&1]
                for s in range(32):ans.add(sum(1<<(v^s) for v in pts))
    assert len(ans)==91440;return ans
def integer(upp,target):
    def dfs(k,totals):
        if k==5:return totals[-1]==target
        i=1<<k
        # One interval enforces every fully assigned subset and every fully assigned complement.
        minimum=max(0,max(target-upp[31^(i|s)]-v for s,v in enumerate(totals)))
        maximum=min(upp[s|i]-v for s,v in enumerate(totals))
        return any(dfs(k+1,totals+[v+j for v in totals]) for j in range(minimum,maximum+1))
    return dfs(0,[0])
def main(record):
    tick=time.process_time();types=json.loads((P/'count.json').read_bytes())['checked']['classes']
    s4,s5,si=[{(i,int(w,16),a) for i,w,a in json.loads(gzip.decompress((P/f).read_bytes()))}
              for f in ('front.json.gz','five.json.gz','integer.json.gz')]
    assert si<=s5<=s4
    negatives=banned();out=[]
    @lru_cache(None)
    def bound(w):
        U=[0]*32
        for a in range(1,32):
            k=a.bit_count()
            U[a]=(sum(CAP[k][project(w,cell)] for cell in chunks(5,a)) if k<5 else min(112,100+w.bit_count()))
            if k>1:
                U[a]=min(U[a],sum(U[a^1<<d] for d in range(5) if a>>d&1)//(k-1))
                U[a]=min([U[a]]+[U[b]+U[a^b] for b in range(1,a) if not b&~a])
        t=U[-1]
        while not integer(U,t):t-=1
        return (min(U[-1],106),min(t,106)) if w in negatives else (U[-1],t)
    for i,ref in enumerate(types):
        for category,coll in enumerate((s4-s5,s5-si,si)):
            rs=sorted(z for z in coll if z[0]==i)
            if not rs:continue
            _,q,m=rs[len(rs)//2];H=ref['space']
            reps=sorted({min(v^h for h in H) for v in range(128)})
            full=sum(1<<x for j,v in enumerate(reps) if q>>j&1 for x in [v^h for h in H])
            assert full.bit_count()==40 and [s for s in range(128) if all(((full>>x)^(full>>(x^s)))&1==0 for x in range(128))]==H
            for k in range(1,5):
                assert all(sum(CAP[k][project(full,t)] for t in chunks(7,a))>=85*k for a in masks(7,k))
            prices=[]
            for a in masks(7,5):
                p=[bound(normalize(project(full,t))) for t in chunks(7,a)]
                prices.append(tuple(map(sum,zip(*p))))
            b=min(p[0] for p in prices);v=min(p[1] for p in prices)
            assert (b>=425)==(category!=0) and (v>=425)==(category==2)
            out.append([i,category,hex(q),hex(full),m,b,v])
    facts=dict(tests=len(out),local_words=bound.cache_info().currsize,rows=out,coord_orbits=[len(s4),len(s5),len(si)])
    dest=P/'physical-audit.json'
    if record:dest.write_text(json.dumps(dict(checked=facts,cpu=round(time.process_time()-tick,3)),indent=1)+'\n')
    else:assert facts==json.loads(dest.read_bytes())['checked']
    print(len(out),bound.cache_info().currsize,round(time.process_time()-tick,3))
if __name__=='__main__':main('--record' in sys.argv)
