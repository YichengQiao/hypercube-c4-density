"""Test the surviving labelled rows by iterating physical half totals."""
import gzip,itertools,json,functools
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
load=lambda f:json.loads(gzip.decompress(f.read_bytes()))
raw=list(map(int,(J/'phase63/transfer/caps.txt').read_text().split()))
cap={};t=0
for d in range(1,5):
    r=2**(2**d);cap[d]=raw[t:t+r];t+=r
b=[80,85,90,95,100,101,104,107,108,109,110,111,112,112,112]
def prepare(h,d,j):
    a=[i for i in range(6)if i!=d]
    pts={x for x in range(64) if x>>d&1==j and h>>x&1}
    def cost(s):
        dirs=[a[i]for i in range(5)if s>>i&1]
        cells={}
        for x in pts:
            z=x&~sum(1<<k for k in dirs)
            y=sum(((x>>k)&1)<<i for i,k in enumerate(dirs))
            cells[z]=cells.get(z,0)+2**y
        cs=cap[len(dirs)]
        return sum(cs[k]for k in cells.values())+cs[0]*(2**(5-len(dirs))-len(cells))
    w=[0]+[cost(m)for m in range(1,31)]
    w.append(min(b[len(pts)],sum(w[31-2**i]for i in range(5))//4))
    return w,len(pts)
@functools.lru_cache(None)
def canonical(h,q):
    pts=[x for x in range(32)if h>>x&1];assert len(pts)==7
    s=sum(2**i for i in range(5)if sum(1 for x in pts if x>>i&1)>3)
    def trans(p):
        return sum(2**sum(((x^s)>>k&1)<<i for i,k in enumerate(p))for x in pts)
    return tuple(sorted(q)),min(trans(p)for p in itertools.permutations(range(5))if [q[i]for i in p]==sorted(q))
spectra=set();seven=set();eight=set()
for n in (131,132):
    for a in load(J/f'phase64/census/atlas{n}.json.gz')['graphs']:
        spectra.add(tuple(sorted(w.bit_count()for w in a[:6])))
        for i,w in enumerate(a[:6]):
            if w.bit_count()==25:
                seven.add(canonical(w^0xffffffff,tuple(v.bit_count()for k,v in enumerate(a[:6])if k!=i)))
            if w.bit_count()==24:
                eight.add((w^0xffffffff,tuple(v.bit_count()for k,v in enumerate(a[:6])if k!=i)))
@functools.lru_cache(None)
def eightOK(h,q):
    for p in itertools.permutations(range(5)):
        pts=[sum(((x>>k)&1)<<i for i,k in enumerate(p))for x in range(32)if h>>x&1]
        gs=tuple(q[i]for i in p)
        for t in range(32):
            if (sum(2**(x^t)for x in pts),gs)in eight:return True
    return False
def test(h,qs,d,marked):
    w,a=prepare(h,d,0);v,c=prepare(h,d,1)
    g=qs[:d]+qs[d+1:];s=sum(g)
    word=lambda j:sum(2**((x%(2**d))|((x>>(d+1))<<d))for x in range(64)if h>>x&1 and x>>d&1==j)
    dot=lambda x,m:sum(y for i,y in enumerate(x)if m>>i&1)
    for t in range(s-v[31],w[31]+1):
        lo=[max(t-w[31-2**i],g[i]-v[2**i])for i in range(5)]
        hi=[min(w[2**i],g[i]-(s-t-v[31-2**i]))for i in range(5)]
        for x in itertools.product(*(range(l,r+1)for l,r in zip(lo,hi))):
            if sum(x)!=t:continue
            y=tuple(g[i]-x[i]for i in range(5))
            if t+32-a>=131 and tuple(sorted((*x,32-a)))not in spectra:continue
            if s-t+32-c>=131 and tuple(sorted((*y,32-c)))not in spectra:continue
            if marked and a==7 and t>=106 and canonical(word(0),x)not in seven:continue
            if marked and c==7 and s-t>=106 and canonical(word(1),y)not in seven:continue
            if marked and a==8 and t>=107 and not eightOK(word(0),x):continue
            if marked and c==8 and s-t>=107 and not eightOK(word(1),y):continue
            if all(dot(x,m)<=w[m] and dot(y,m)<=v[m]for m in range(1,31)):return True
    return False
if __name__=='__main__':
    rows=[r for l in load(D/'rows-253.json.gz')['checked']['groups'].values()for r in l['rows']]
    out=[next(([d,marked] for marked in [False,True]for d in range(5,-1,-1)if not test(int(h,16),p,d,marked)),None)for h,*p in rows]
    print(len(seven),out)
    assert len(out)==25 and all(v is not None for v in out)
