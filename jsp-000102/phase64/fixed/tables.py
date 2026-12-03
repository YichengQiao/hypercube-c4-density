from input64 import *
from functools import cache
from itertools import product
from collections import Counter
import subprocess as sp,tempfile,hashlib
LOCAL=[(x,y) for x in range(16) for y in range(x+1,16) if (x^y).bit_count()==1]
BYSIDE=[sum(1<<i for i,(x,y) in enumerate(LOCAL) if x^y==1<<k) for k in range(4)]
def digest(x):return hashlib.sha256(x).hexdigest()
def generate(exe):
    need={m:c for *_,cuts in rows().values() for axes,masks,caps in cuts for m,c in zip(masks,caps)}
    data=sp.check_output([exe],input=''.join(f'{m} {c}\n' for m,c in sorted(need.items())).encode())
    it=iter(data.splitlines());tables={}
    for m,c in sorted(need.items()):
        num,n=map(int,next(it).split());assert num==m and n>0
        pairs=tuple(tuple(map(int,next(it).split())) for _ in range(n))
        assert list(pairs)==sorted(set(pairs)) and all(not hi&~lo and lo.bit_count()+hi.bit_count()==c for lo,hi in pairs)
        tables[m]=pairs
    assert next(it,None) is None
    return tables
def physical_patterns(t,axes,masks):
    cells=dict(raw.faces())[axes]
    slots={e:i for i,e in enumerate(raw.geometry()[0])}
    for (points,_),m in zip(cells,masks):
        ids=[slots[(points[x],points[y])] for x,y in LOCAL]
        yield ids,t[m]
def vectors(t,m):
    return {tuple((lo&s).bit_count()+(hi&s).bit_count() for s in BYSIDE) for lo,hi in t[m]}
def check_sums(t,masks):
    sets=[vectors(t,m) for m in masks]
    def side_sum(gs):
        found={(0,0,0,0)}
        for g in gs:found={tuple(x+y for x,y in zip(a,b)) for a in found for b in g}
        return found
    a=side_sum(sets[:4]);b=side_sum(sets[4:])
    possible=sum(tuple(85-x for x in v) in b for v in a)
    return [len(z) for z in sets],possible
if __name__=="__main__":
    import sys
    t=generate(sys.argv[1])
    for i,(*_,cuts) in rows().items():
        axes,masks,caps=cuts[0]
        print(i,[len(t[m]) for m in masks],check_sums(t,masks),flush=True)
