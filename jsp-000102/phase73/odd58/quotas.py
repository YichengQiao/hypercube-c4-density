"""Recheck the permitted masks of the enumeration using only the atlas."""
from run import *
from itertools import permutations
def possible():
    b=json.loads(gzip.decompress((J/'phase64/census/atlas132.json.gz').read_bytes()))['graphs']
    assert len(b)==122
    types={tuple(sorted(u.bit_count() for u in row[:6])) for row in b}
    assert min(min(t)for t in types)>=20
    near=set()
    for p in types:
        if 24 not in p:continue
        v=list(p);v.remove(24)
        for q in set(permutations(v)):
            near.add(tuple(sorted([37]+[x+y for x,y in zip(q,[19,19,21,21,21])])))
    far=set()
    for p in types:
      for t in types:
        for q in set(permutations(t)):
            far.add(tuple(sorted(85-x-y for x,y in zip(p,q))))
    allowed={tuple(row) for row in json.loads((D.parent/'near246/screen.json').read_text())['checked']['remaining']if min(row)==37}
    assert not (near&far)-allowed
    return sorted(near&far)
if __name__=='__main__': print(possible())
