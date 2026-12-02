"""Condition a genuine four-cube on two complete directions and retain the exact two-direction frontier."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json,sys,time
P=Path(__file__).resolve().parent
def line(n,d):return [(x,x+(1<<d)) for x in range(1<<n) if not x&(1<<d)]
e=[line(4,d) for d in range(4)]
lookup={v:(d,k) for d,c in enumerate(e) for k,v in enumerate(c)}
all_masks=(1<<256)-1
card=[sum(1<<z for z in range(256) if z.bit_count()==k) for k in range(9)]
def squares():
    fixed=[];single=[[],[]];double=[]
    for i,j in combinations(range(4),2):
        a,b=1<<i,1<<j
        for v in range(16):
            if v&(a|b):continue
            ids=[lookup[k] for k in [(v,v+a),(v,v+b),(v+a,v+a+b),(v+b,v+a+b)]]
            sel=sum(1<<(8*d+k) for d,k in ids if d<2)
            need=[sum(1<<k for d,k in ids if d==q) for q in (2,3)]
            if i<2 and j<2:fixed.append(sel)
            elif i<2:
                idx=j-2;n=need[idx];single[idx].append((sel,sum(1<<z for z in range(256) if z&n==n)))
            else:double.append(need)
    return fixed,single,double
fixed,single,double=squares()
cross=[sum(1<<v for v in range(256) if not any((u&a)==a and (v&b)==b for a,b in double)) for u in range(256)]
@lru_cache(None)
def local(m):
    if any(m&r==r for r in fixed):return None
    allowed=[all_masks,all_masks]
    for d in (0,1):
        for mask,bad in single[d]:
            if m&mask==mask:allowed[d]&=~bad
    bank=[0]*9
    possible=allowed[0]
    while possible:
        bit=possible&-possible;possible^=bit
        u=bit.bit_length()-1;bank[u.bit_count()]|=cross[u]
    return tuple(max((k for k in range(9) if bank[r]&allowed[1]&card[k]),default=-999) for r in range(9))

def tables(G,axes):
    a,b,x,y=axes;free=sum(1<<d for d in axes)
    embedding=[sum((z>>k&1)<<d for k,d in enumerate(axes)) for z in range(16)]
    masksets=[]
    for low in range(256):
        if low&free:continue
        m=0
        for d in (0,1):
            for j,(s,t) in enumerate(e[d]):
                if (low|embedding[s],low|embedding[t]) in G:m|=1<<(8*d+j)
        masksets.append(m)
    return masksets
def max_other(masks,need):
    frontier=[0]
    for m in masks:
        t=local(m)
        if t is None:return -999
        new=[-999]*(min(need,len(frontier)+7)+1)
        for r,maximum in enumerate(t):
            if maximum<0:continue
            for a in range(min(len(frontier),len(new)-r)):
                b=frontier[a]+maximum
                if b>new[a+r]:new[a+r]=b
        frontier=new
    return frontier[need]
def compute(name):
    G={tuple(map(int,l.split())) for l in (P/(name+'.edges')).read_bytes().splitlines()}
    n=[sum(x^y==1<<i for x,y in G) for i in range(8)]
    out=[];details=[]
    for a,b in combinations(range(8),2):
        failure=None
        for x,y in combinations([d for d in range(8) if d not in (a,b)],2):
            ms=tables(G,(a,b,x,y));best=max_other(ms,n[x])
            if best<n[y]:
                failure=[x,y,best];break
        out.append([a,b,failure])
    return dict(fixed_pairs=out,closed=sum(row[-1] is not None for row in out))
def main(record):
    tick=time.process_time();out={r:compute(r) for r in ['one','eleven','twentytwo','cap18']}
    path=P/'sections.json';cost=round(time.process_time()-tick,3)
    if record:path.write_text(json.dumps(dict(checked=out,cpu=cost),indent=1)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==out
    print({k:v['closed'] for k,v in out.items()},cost,local.cache_info(),flush=True)
if __name__=='__main__':main('--record' in sys.argv)
