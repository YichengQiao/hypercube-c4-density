"""Coordinate quotas compatible with the two far six-cubes."""
from pathlib import Path
import json,gzip,itertools,collections
J=Path(__file__).resolve().parents[2]
def get(n):
    a=json.load(gzip.open(J/f'phase64/census/atlas{n}.json.gz'))['graphs']
    return sorted({tuple(sorted(x.bit_count()for x in row[:6]))for row in a})
def catalogue():
    out=set()
    for a in get(132):
        for rec in get(131):
            for b in set(itertools.permutations(rec)):
                z=tuple(sorted(85-i-j for i,j in zip(a,b)))
                if z[0]<36 or z[-1]>45 or sum(z[2:])>170:continue
                out.add((z,tuple(sorted(zip(a,b)))))
    return sorted(out)
if __name__=='__main__':
    c=catalogue();q=set(a for a,b in c)
    print(len(c),len(q),collections.Counter(x[0]for x in q))

