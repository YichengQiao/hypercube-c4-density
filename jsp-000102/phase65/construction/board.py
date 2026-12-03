"""A horizontal slot is absent, present on one shore, or present on both."""
from pathlib import Path
from itertools import combinations
import sys
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parents[1]/'phase64/layers'))
from physical import as_bank,from_bank,shores,describe,glue
ED=[tuple(sorted((x,x^(1<<d)))) for d in range(7) for i in range(64)
    for x in [i|((i.bit_count()&1)<<6)]]
idx={e:j for j,e in enumerate(ED)}
SQUARES=[tuple(idx[e] for e in ((v,v+a),(v,v+b),(v+a,v+a+b),(v+b,v+a+b)))
         for i,j in combinations(range(7),2) for a,b in [(1<<i,1<<j)] for v in range(128) if not v&(a|b)]
def read(name):
    pairs=[tuple(map(int,s.split())) for s in (D/name).read_bytes().splitlines()]
    assert len(pairs)==len(set(pairs))
    return set(pairs)
def write(name,g):(D/name).write_bytes(''.join(f'{x} {y}\n' for x,y in sorted(g)).encode())
def source():
    original=read('source.edges');a,b=shores(original,7)
    role=[int(e in a)+int(e in b) for e in ED];hist=[role.count(v) for v in range(3)]
    assert hist==[42,214,192] and describe(original,8)['squares'][4]==0
    return a,b,role
