from itertools import combinations
import json
from pathlib import Path
if not __debug__:raise RuntimeError('assertions required')
D=Path(__file__).resolve().parent
axes=(5,6,7);F=set(range(6))
edges={8*x+i for i in range(8) for x in range(256) if not x>>i&1}
def ends(e):return (e//8,e//8 | (1<<(e%8)))
def cut(B):return {e for e in edges if sum(x in B for x in ends(e))==1}
def odd(E):return all(len(f&E)%2 for f in squares)
def pairs(L):return [list(ends(e))for e in sorted(L)]
squares=[]
for x in range(256):
    for i,j in combinations(range(8),2):
        a,b=1<<i,1<<j
        if x&(a|b):continue
        squares.append({8*x+i,8*x+j,8*(x+a)+j,8*(x+b)+i})
A={8*x+i for x in F for i in (6,7)}|{8*x+3+(x==4) for x in F if x!=5}
H={e for e in edges if (e//8&((1<<(e%8))-1)).bit_count()%2}
score,spin=(D/'spin.txt').read_text().split()
H^=cut({x for x,v in enumerate(spin) if v=='1'})
assert len(H)==int(score)==682
assert A<=H and odd(H)
G=H-A
rep=[{e for e in (A^cut(F) if i==axes[0] else A)if e%8!=i}for i in axes]
for k,Q in zip(axes,rep):
    assert len(Q)==11
    assert all(len(f&(G^Q))%2 for f in squares if all(e%8!=k for e in f))
assert len(A)==17 and not any(f<=G for f in squares)
def packing(R,allowed,A=A):
    if not R:return []
    candidates={e:[j for j,f in enumerate(squares) if f<=allowed and f&A=={e}] for e in sorted(R)}
    e=min(candidates,key=lambda e:len(candidates[e]))
    for j in candidates[e]:
        tail=packing(R-{e},allowed-squares[j],A)
        if tail is not None:return [sorted(squares[j])]+tail
chosen=packing(A,edges)
assert len(set().union(*(set(q)for q in chosen)))==68
assert all(len(set(q)&G)%2==0 for q in chosen)
data=dict(cuts=list(axes),encoding='bit 8*lower+direction; sparse 2048-bit word',
          size=len(G),graph=hex(sum(1<<e for e in G)),to_full=sorted(A),
          horizontal=[sorted(a)for a in rep],disjoint=chosen)
data["packs"]=[packing(A,{e for e in edges if e%8!=k},A)for A,k in zip(rep,axes)]
print(json.dumps(data,indent=2))
