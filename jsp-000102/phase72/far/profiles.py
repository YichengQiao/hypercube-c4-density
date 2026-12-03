from collections import Counter
from pathlib import Path
from itertools import permutations,combinations_with_replacement
import gzip,json
D=Path(__file__).resolve().parent
J=D.parents[1]
atlas=J/'phase64/census/atlas132.json.gz'
def graphs():
    src=json.loads(gzip.decompress(atlas.read_bytes()))['graphs']
    return [row[:6] for row in src]
def stats():
    g=Counter(tuple(sorted(x.bit_count()for x in u)) for u in graphs())
    req={}
    for p,q in combinations_with_replacement(g,2):
        for b in set(permutations(q)):
            a=tuple(sorted(85-x-y for x,y in zip(p,b)))
            if a[0]<38 or a[-1]>44 or sum(a[-4:])>168:continue
            req.setdefault(a,set()).add((p,q))
    return g,req
if __name__=='__main__':
    g,r=stats()
    print(len(g),len(r),sum(len(v)for v in r.values()))
    for i,j in g.items():print(i,j)
    for k in sorted(r):print(k,len(r[k]))
