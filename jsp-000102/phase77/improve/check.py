"""Q3 validation from all its physical edges. Python 3.10+."""
from itertools import combinations,permutations
import json,time
if not __debug__:raise ValueError("do not use -O")
start=time.process_time()
edges=[(x,x|a) for a in (1,2,4) for x in range(8) if not x&a]
squares=[{(x,x|a),(x,x|b),(x|a,x|a|b),(x|b,x|a|b)}
         for a,b in combinations([1,2,4],2) for x in range(8) if not x&(a|b)]
valid=equal=0
for mask in range(4096):
    g={e for i,e in enumerate(edges) if mask>>i&1}
    if any(s<=g for s in squares):continue
    valid+=1
    H={x for x in range(4) if (x,x|4) not in g}
    b=[len(H^{x^i for x in H})//2 for i in (1,2,3)]
    sides=sum(y-x!=4 for x,y in g)
    for v,w in permutations(range(3),2):
        gap=8+len(H)+2*b[v]+b[w]-2*sides
        assert gap>=0
        equal+=gap==0

# A disjoint family of 32 cells demonstrating simultaneous thresholds.
# No cross-cell edges are asserted. Holes numbers per cell: fourteen 1s,
# one 2 in the first direction, six 4s and eleven 0s.
sets=[{0}]*14+[{0,1}]+[set(range(4))]*6+[set()]*11
assert sum(map(len,sets))==40
B=[sum(len(H^{x^i for x in H})//2 for H in sets) for i in (1,2,3)]
assert B==[14,16,16]
# Check one possible assignment with 85 edges in each direction.
def attainable(H):
    E={(x,x|4) for x in range(4) if x not in H}
    for word in range(256):
        g=E|{e for i,e in enumerate(edges[:8]) if word>>i&1}
        if any(s<=g for s in squares):continue
        if [sum(y-x==a for x,y in g) for a in (1,2)]==([3,3] if H else [2,2]):
            return word
    raise AssertionError(H)
witness={str(sorted(H)):attainable(H) for H in sets}
assert sum(3 if H else 2 for H in sets)==85
print(json.dumps(dict(masks=4096,square_free=valid,comparisons=6*valid,tight=equal,
    cell_family_mixed=B,light_masks=witness,cpu_seconds=time.process_time()-start),indent=2))
