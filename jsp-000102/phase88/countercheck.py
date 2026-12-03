"""Test the guarded ring cut on active, inactive and below-threshold layouts."""
import decision88 as v
from pathlib import Path
import sys,json
P=Path(__file__).resolve().parent
book=json.loads((P/'ring/witness.json').read_bytes())
H=set(tuple(r)for r in book['682']['edges'])
G=set(tuple(r)for r in book['680']['edges'])
e,_,f=v.model.cube(8);L=len(e)
c=v.model.Counter(2*L)
r,h,C=v.counters(c,L,e,f)
assert not any((b,a)in H for a,b in e)
def signs(S,k):
    out=[(j+k if (a,b)in S else -j-k)for j,(a,b)in enumerate(e,1)]
    assert sum(a>0 for a in out)==len(S)
    return out
cases=[(G,False),(G|{(34,35)},True),(G-{(2,3),(4,5)},True)]
with v.Solver(name='g4',bootstrap_with=c.clauses)as s:
    for X,a in cases:
        mask=signs(X,0)+signs(H^X,L)
        assert s.solve(assumptions=mask)==a
        print(len(X),len(H-X),len(X-H),a)
