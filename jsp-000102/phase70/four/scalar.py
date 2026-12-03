import itertools, collections, gzip,json,time,sys
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
from functools import cache
def census():
    out=collections.defaultdict(set)
    for n in (131,132):
        atlas=json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
        half=[[sum(1<<x for x in range(32) if not x>>(i-(i>d))&1) for d in range(6)] for i in range(6)]
        for row in atlas:
            for i in range(6):
                xy=[((v&half[i][d]).bit_count(),(v&~half[i][d]).bit_count()) for d,v in enumerate(row[:6]) if i!=d]
                out[n].add(tuple(sorted(xy)))
                out[n].add(tuple(sorted((y,x) for x,y in xy)))
    return out
if __name__=='__main__':
    bank=census()
    print([(n,len(s),sum(1 for arr in s if sum(x+y for x,y in arr)==n-24)) for n,s in bank.items()])

