"""Seek labelled 466 positive controls by forcing three known stars and repairing their neighbours."""
import argparse,hashlib,json,random,time
from itertools import combinations
from pathlib import Path
from check import HERE,XS,crossings,physical
R={0,15,243}
WV=[(1<<a)|(1<<b) for a,b in combinations(range(8),2)]
ALL=[i for i in range(256) if i.bit_count()<=6]
def make():
    source=HERE.parents[2]/'verification/q8_odd_square_682.json'
    base=crossings(json.loads(source.read_bytes())['edges'])
    rng=random.Random(650466)
    # Optimize a legal substar for every even point whose distance to a newly full root is two.
    ds={v:[v^r for r in R if (v^r).bit_count()==2] for v in XS if v not in R}
    legal={v:[m for m in ALL if all((m&d)!=d for d in ds[v])] for v in ds}
    def trim(v,m):return max((m&t for t in legal[v]),key=lambda t:t.bit_count())
    prices={v:{m:trim(v,m) for m in set(base)} for v in ds if ds[v]}
    states=[]
    for t in range(256):
        m={x:(255 if x in R else prices[x][base[x^t]] if ds[x] else base[x^t]) for x in XS}
        states.append((sum(v.bit_count() for v in m.values()),t,m))
    states.sort(reverse=True,key=lambda v:v[:2]);best=None
    for score,t,m0 in states[:32]:
        for vrep in range(2):
            m=m0.copy();xx=list(ds);rng.shuffle(xx)
            for x in xx:
                bmask=m[x]
                if bmask.bit_count()==6:continue
                forbidden=[d for d in WV if m[x^d]&d==d]
                possibilities=(v for v in legal[x] if v&bmask==bmask and all(v&d!=d for d in forbidden))
                m[x]=max(possibilities,key=int.bit_count)
            rank=(sum(v.bit_count() for v in m.values()),min(v.bit_count() for v in m.values()))
            if best is None or rank>best[0]:best=rank,m
    _,m=best;E=[(x,x^1<<i) for x in XS for i in range(8) if m[x]>>i&1]
    ans=physical(E);assert ans['squares']==0 and ans['shores'][0]['roots']==sorted(R)
    return ''.join(str(x)+' '+str(y)+'\n' for x,y in E),ans
if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('--record',action='store_true');o=q.parse_args()
    t=time.process_time();s,ans=make();dt=round(time.process_time()-t,4);f=HERE/'control.edges'
    if o.record:f.write_text(s,encoding='ascii',newline='\n')
    else:assert f.read_bytes()==s.encode()
    print(ans['edges'],ans['shores'][0],dt)
