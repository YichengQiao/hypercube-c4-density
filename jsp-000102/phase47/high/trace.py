"""Physical common-five-face invariant between low-cost sixes and active six-roots."""
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent;J=HERE.parents[1]
def projections(n,d):
    full=[(x,x^1<<a) for a in range(n) for x in range(1<<n) if not x>>a&1]
    ix={e:j for j,e in enumerate(full)}
    small=[(x,x^1<<a) for a in range(d) for x in range(1<<d) if not x>>a&1]
    result=[]
    for axes in combinations(range(n),d):
        free=sum(1<<a for a in axes)
        embedded=[sum(1<<a for j,a in enumerate(axes) if x>>j&1) for x in range(1<<d)]
        for y in range(1<<n):
            if y&free:continue
            result.append([ix[u|y,v|y] for u,v in [(embedded[x],embedded[z]) for x,z in small]])
    return result
def signature(g):
    rows=[0]*32;counts=[]
    k=0
    for a in range(5):
        count=0
        for x in range(32):
            if x>>a&1:continue
            if g>>k&1:
                rows[x]+=1;rows[x^1<<a]+=1;count+=1
            k+=1
        counts.append(count)
    return tuple(sorted(rows)),tuple(sorted(counts))
def cut(g,vec):return sum((g>>a&1)<<j for j,a in enumerate(vec))
def orbit(g):
    edges=[(x,x^1<<i) for i in range(5) for x in range(32) if not x>>i&1]
    bits={e:1<<j for j,e in enumerate(edges)}
    keep=[e for j,e in enumerate(edges) if g>>j&1]
    imgs=set()
    for p in permutations(range(5)):
        v=[sum(1<<a for j,a in enumerate(p) if x>>j&1) for x in range(32)]
        perm=[(v[x],v[y]) for x,y in keep]
        for z in range(32):
            imgs.add(sum(bits[tuple(sorted((x^z,y^z)))] for x,y in perm))
    return imgs
def model():
    lh=json.load(open(J/'phase18/geometry/summary-7c.json'))['checked']['classes']
    he=json.load(open(J/'phase46/high/overlap.json'))['checked']['patterns']
    c6=projections(6,5);c7=projections(7,5);res=[]
    aset=[{cut(int(h,16),p) for p in c7} for h,_ in he]
    unique={};look={}
    for v,h,n,e,k in lh:
        known=set()
        for p in c6:
            w=cut(h,p)
            if w not in look:
                maps=orbit(w);ref=min(maps);unique[ref]=maps;look.update({i:ref for i in maps})
            known.update(unique[look[w]])
        res.append((e,v,[len(z&known) for z in aset]))
    return res
if __name__=='__main__':print(model())

