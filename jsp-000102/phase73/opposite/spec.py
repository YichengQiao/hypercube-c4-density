import sys,itertools,collections,json,gzip
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path.insert(0,str(D.parent/'near248'))
from audit import survivors
def templates():
    return collections.Counter(tuple(sorted(q))for qs in survivors().values()for q in qs if min(q)==37)
def far(n):
    with gzip.open(J/f'phase64/census/atlas{n}.json.gz')as f:
        return json.load(f)['graphs']
def spectra(n):
    return collections.Counter(tuple(sorted(x.bit_count()for x in row[:6]))for row in far(n))
def allowed(f,q):
    req=list(85-x for x in q)
    for v in set(itertools.permutations(f)):
        w=tuple(sorted(n-i for n,i in zip(req,v)))
        if w[0]>=18 and w[-1]<=26:yield w
if __name__=='__main__':
    t=templates()
    f=spectra(132)
    print(t)
    r={w for q in t for v in f for w in allowed(v,q)}
    print(len(r),collections.Counter(w[0]for w in r))
    print(sorted(v for v in r if v[0]==21))
