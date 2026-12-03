"""Validate directly on vertex pairs. No import from the generator."""
from pathlib import Path
import json,itertools,re
from collections import Counter
if not __debug__:raise ValueError
d=Path(__file__).resolve().parent
def edge(x,y):return tuple(sorted((x,y)))
H=json.loads((d.parents[2]/'verification/q8_odd_square_682.json').read_bytes())['edges']
edges={edge(x,x^(1<<i)) for i in range(8)for x in range(256)}
assert len(H)==682
H={edge(x,y)for x,y in H}
assert len(H)==682 and H<=edges
squares=set()
for x,y in itertools.combinations(range(256),2):
    if (x^y).bit_count()!=2:continue
    u=x^((x^y)&-(x^y));v=x^y^u
    squares.add(frozenset(edge(a,b)for a in [x,y]for b in [u,v]))
assert len(squares)==1792 and all(len(f&H)%2 for f in squares)
def col(e):return e[0]^e[1]==8
t=json.loads((d/'input.json').read_bytes())[-1]
text=(d.parent/'Example82.lean').read_text('utf-8')
lit=json.loads(re.search(r'def blocks.*?:=\s*(.*?)\s*def tab',text,re.S).group(1))
assert lit==[z[2] for z in t] and len(lit)==16
W=set()
for k in range(17):
    if k:W.update((n//8,(n//8)^(1<<(n%8)))for n in lit[k-1])
    assert len(W)==5*k and W<=edges
    C={e for e in W if col(e)}
    assert len(C)==k and all((u[0]^v[0]).bit_count()>=3 for u,v in itertools.combinations(C,2))
    G=H^W
    assert len(G)==682-3*min(k,7)-5*max(0,k-7) and all(f-G for f in squares)
    S={f for f in squares if not len(f&G)%2}
    weight={f:1+any(map(col,f))for f in S}
    assert len(S)==23*k and sum(weight.values())==26*k
    a=Counter()
    for f,m in weight.items():
        for e in f:a[e]+=m
    assert all(a[e]<=5+(e in C)for e in edges)
    print(k,len(G),len(S),sum(weight.values()),len(C),max(a[e] for e in edges-W))
