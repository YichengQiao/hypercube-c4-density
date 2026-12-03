"""Coordinate-aligned finite Q7 groups. Input order is unchanged."""
from pathlib import Path
import sys, gzip,json,itertools,math,functools,operator
from collections import Counter
HERE=Path(__file__).resolve().parent;J=HERE.parents[1]
sys.path.insert(0,str(J/'phase86/batch'))
import focus
old=focus.old
def roots():
 S=[]
 for r,Z in json.load(gzip.open(J/'phase84/spectrum/exact.json.gz'))['3']:
    for m in Z:
        columns=[a|b<<32 for a,b in zip(r[:6],r[6:])]+[m]
        assert list(map(int.bit_count,columns))==[47,45,45,43,42,42,37]
        S.append(sum(w<<(64*i)for i,w in enumerate(columns)))
 assert len(S)==99
 return S
def swap(g):
 p=[0,2,1,3,4,5,6];out=0
 for i,b in itertools.product(range(7),range(64)):
    if not g>>(64*i+b)&1:continue
    v=b+((b>>i)<<i)
    x=v if (v>>1^v>>2)&1==0 else v^6
    d=p[i]
    assert not x>>d&1
    out|=1<<(64*d+x-((x>>(d+1))<<d))
 return out
def partition(distance=4):
 F=roots()
 ids=set(range(99));out=[]
 while ids:
    i=min(ids)
    k=[i];ids.remove(i)
    for u in k:
        for j in sorted(ids):
            if (F[u]^F[j]).bit_count()<=distance:k.append(j);ids.remove(j)
    k.sort()
    h=functools.reduce(operator.and_,(F[j]for j in k))
    checks=[]
    for fn in [lambda g:g,swap]:
        cells=old.chart(fn(h))[0];book=[old.chart(fn(F[j]))[0]for j in k]
        checks.append(all(any(c==m[x] for m in book)for x,c in enumerate(cells)))
    out.append((k,301-h.bit_count(),h,checks))
 return out
if __name__=='__main__':
 for k in [2,4,6,8,12]:
    part=partition(k)
    print(k,len(part),Counter((len(x),n,tuple(c))for x,n,h,c in part))
 print([(ids,n,checks)for ids,n,h,checks in partition()])
