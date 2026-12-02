"""Coordinate models in increasing lower endpoint / direction of the two Q3 layers."""
from functools import cache
from itertools import combinations, permutations
@cache
def edges(n):
    if n==4:
        e=edges(3)
        return e+tuple((x+8,i) for x,i in e)+tuple((x,3) for x in range(8))
    return tuple((x,i) for x in range(1<<n) for i in range(n) if not x>>i&1)

@cache
def iso4():
    ee=edges(4); idx={q:i for i,q in enumerate(ee)}
    p=[]
    for perm in permutations(range(4)):
        trans=[sum(((x>>i)&1)<<perm[i] for i in range(4)) for x in range(16)]
        for a in range(16):
            p.append(tuple(idx[((a^trans[x])&~(1<<perm[i]),perm[i])] for x,i in ee))
    return p
def iso_set(m):
    on=[i for i in range(32) if m>>i&1]
    return {sum(1<<p[i] for i in on) for p in iso4()}

def actual(raw):
    cs={}
    orbs=[]
    for m,z in raw:
        if m in cs:
            assert cs[m]==z
            continue
        orbit=iso_set(m)
        assert all(x not in cs for x in orbit)
        cs.update(dict.fromkeys(orbit,z)); orbs.append((min(orbit),z,len(orbit)))
    return cs,sorted(orbs)

if __name__=='__main__':
    import gzip,collections
    raw=[tuple(map(int,l.split())) for l in gzip.decompress(open('local.txt.gz','rb').read()).splitlines()]
    cs,orbs=actual(raw)
    print('labels',len(cs),'orbits',len(orbs))
    print(collections.Counter((m.bit_count(),len(str(-z))) for m,z,n in orbs))
    print(sorted(orbs,key=lambda q:-q[1])[:5])
