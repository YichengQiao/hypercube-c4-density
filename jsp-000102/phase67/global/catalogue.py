"""Link actual local-star histograms of high six-faces to the signed loss demand."""
from itertools import combinations
from pathlib import Path
from collections import Counter
from math import comb
import json,gzip
D=Path(__file__).resolve().parent
J=D.parents[1]
def high():
    result={}
    for n in (131,132):
        hist=Counter()
        for row in json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']:
            stars=[0]*64
            for i,w in enumerate(row[:6]):
                for x in range(64):
                    y=x|1<<i
                    if x!=y and w>>((x&((1<<i)-1))|((x>>(i+1))<<i))&1:
                        stars[x]|=1<<i;stars[y]|=1<<i
            assert sum(m.bit_count() for m in stars)==2*n
            for b in (0,1):
                ds=[m.bit_count() for x,m in enumerate(stars) if x.bit_count()%2==b]
                if min(ds)<3:continue
                f=tuple(x for x,m in enumerate(stars) if x.bit_count()%2==b and m==63)
                hist[tuple(ds.count(i) for i in range(3,7)),tuple(sorted((x^y).bit_count() for x,y in combinations(f,2)))]+=1
        result[n]=hist
    return result
if __name__=='__main__':
    for n,h in high().items():print(n,len(h),h)

