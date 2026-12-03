import itertools,collections
from scan71 import *
from functools import cache
def sites(v):
    return [x for x in range(32)if v>>x&1]
@cache
def stabilizer(h):
    pts=sites(h);out=[]
    for p in itertools.permutations(range(5)):
        T=[sum(1<<t for d,t in enumerate(p)if x>>d&1)for x in range(32)]
        for z in pts:
            k=z^T[pts[0]]
            if all(h>>(T[v]^k)&1 for v in pts):
                out.append((tuple(1<<(t^k)for t in T), [p.index(d)for d in range(5)]))
    return out
def run(record):
    clock=cpu()
    for p in (39,40,41,42):
        rows=read(D/f'scan{p}.json.gz')['checked']['rows']
        where={tuple(row):ix for ix,row in enumerate(rows)}
        root=[-1]*len(rows);reps=[]
        for i,(idx,W,*q) in enumerate(rows):
            if root[i]!=-1:continue
            reps.append(i);h=W%2**32;m=sites(W>>32)
            for T,perm in stabilizer(h):
                q1=tuple(q[j]for j in perm)
                r=(idx,h+sum(T[x]for x in m)*2**32,*q1,p)
                pos=where[r]
                assert root[pos] in (-1,i)
                root[pos]=i
        assert -1 not in root
        print(p,len(reps),collections.Counter(rows[id][0]for id in reps),round(cpu()-clock,3))
        verify(D/f'classes{p}.json.gz',dict(root=root,reps=reps),cpu()-clock,record); clock=cpu()
if __name__=='__main__':run('--record'in sys.argv)
