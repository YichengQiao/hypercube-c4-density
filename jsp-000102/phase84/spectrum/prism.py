"""A 4+9 split at the 38 column of a profile-A (51,246) facet."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'phase83/loose'))
import prisms as p
from prisms import root,time,cores,it,gzip,json,hashlib,Counter,sp,resource
source=p.source
def lower(t):return [t-80,20,20,20,20]
def data(t):
    return json.load(gzip.open(root/f'phase64/census/atlas{231-t}.json.gz'))['graphs']
def spec(k):return json.loads((root/'phase81/q4/ledger.json').read_bytes())['pending'][k]
def run(d,t,export):
    p.here=here
    p.source=lambda t,export:source(102,export).replace('102',str(t)).replace('popcount(h)==6','popcount(h)==4').replace('k=63','k=15').replace('906192','35960')
    p.choices=lambda t:[lower(t)]
    p.run(d,t,export)
def mass(t,k):
    target=spec(k)[1:];a=lower(t)
    counts=Counter()
    for row in data(t):
        vs=sorted(x.bit_count()for x in row[:6])
        if 23 not in vs:continue
        mult=vs.count(23);vs.remove(23)
        counts[tuple(vs)]+=row[6]*mult
    b={}
    for z,n in counts.items():
        P=set(it.permutations(z))
        c=sum(sorted(x+y for x,y in zip(w,a))==target for w in P)
        assert n%(6*len(P))==0
        if c:b[z]=c*n//(6*len(P))
    return b
if __name__=='__main__':
    t=int(sys.argv[2]);run(Path(sys.argv[1]),t,'--bank'in sys.argv)
    print([(k,mass(t,k))for k in [8,9]])
