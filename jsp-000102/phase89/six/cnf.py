from pathlib import Path
import sys
DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR.parents[1]/'phase88/zero'))
from model import *
HERE=DIR
def model(i):
    ws=(DIR/'tails.txt').read_text().splitlines()
    d,*raw=map(int,ws[int(i)].split())
    assert d==67 and len(set(raw))==15
    edges=[edge(e//8,e%8) for e in raw]
    m=set(edges[:6]);a=set(edges[6:])
    cs=[[1]]+[[source(e)]for e in edges[:6]]+[[-source(e)]for e in edges[6:]]
    for e,(x,y) in enumerate(EDGES):
        ref=(x&((x^y)-1)).bit_count()%2
        for b,c in product(range(2),repeat=2):
            cs.append([(-1 if b else 1)*(x+1),(-1 if c else 1)*(y+1),(1 if b^c^ref else -1)*source(e)])
    lo=[5]*256;hi=[6]*256
    for e in edges[6:]:
        n=0
        for sq in INC[e]:
            f=sq[sq.index(e)^1];b=bool(m.intersection(sq))
            cs.append([source(f) if b else -source(f)])
            if b:
                n+=1
                cs.extend([source(g)]for g in sq if g not in (e,f))
        assert n in [1,2,3]
        for x in EDGES[e]:
            lo[x]=4+(n==3);hi[x]=4+(n>=2)
    for x,es in enumerate(STARS):
        cs.extend(list(q) for q in combinations(map(source,es),9-lo[x]))
        cs.extend([-v for v in q]for q in combinations(map(source,es),hi[x]+1))
    return cs
