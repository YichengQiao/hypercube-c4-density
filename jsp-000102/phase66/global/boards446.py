"""Normalize each signed marginal vector first, retaining every actual pair board."""
from itertools import permutations,product
from collections import defaultdict
from pathlib import Path
import json
D=Path(__file__).resolve().parent
ROOT=(0,15,113)
def maps():
    for p,q in product(permutations((1,2,3)),permutations((4,5,6))):
        im=(0,*p,*q,7)
        yield im
        yield tuple((x+3 if 1<=x<=3 else x-3 if 4<=x<=6 else x) for x in im)
def transform(arr,p):
    return tuple(arr[2*p.index(i//2)+i%2] for i in range(16))
def board_map(board,p):
    t=lambda x:2*p[x//2]+x%2
    return tuple(sorted(16*min(t(a//16),t(a%16))+max(t(a//16),t(a%16)) for a in board))
def group():
    pri={i:(h,tuple(l),tuple(m)) for i,h,n,l,m in json.loads((D/'pool.json').read_bytes())['remaining']}
    classes=defaultdict(set)
    for i,n,words in json.loads((D/'residual.json').read_bytes())['report']:
        if not words:continue
        h,l,m=pri[i];assert h==0
        key,p=min(((transform(l,p),transform(m,p)),p) for p in maps())
        for w in words:classes[key].add(board_map(w,p))
    assert len(classes)==11
    return [(a,b,tuple(sorted(v))) for (a,b),v in sorted(classes.items())]
def marks(w):
    from collections import Counter
    return Counter((a//32,(a%16)//2,(a//16)%2,a%2) for a in w)
if __name__=='__main__':print([(i,len(w)) for i,(l,m,w) in enumerate(group())])

