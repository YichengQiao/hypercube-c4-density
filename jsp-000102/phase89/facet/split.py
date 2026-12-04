from pathlib import Path
from itertools import product,permutations
from collections import Counter
import gzip,json,sys
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
quota={8:(41,41,41,42,43),9:(41,41,42,42,42)}
def table():
 out=set()
 for s in json.load(gzip.open(ROOT/'phase85/q5/tables.json.gz'))['prof'].splitlines():
    z=tuple(map(int,s.split()))
    q=tuple(sum(z[i:i+2])for i in range(0,10,2))+(z[-1],)
    for n in range(130-sum(q[:5]),q[5]+1):
       v=(*q[:5],n)
       for i,a in enumerate(v):
          if 5<=32-a<=8:out.add((32-a,tuple(sorted(v[:i]+v[i+1:]))))
 return out
def modes(k):
 ok=table();q=quota[k];y=Counter()
 for h,u in [(5,100),(5,101),(6,101),(6,102),(6,103),(6,104)]:
    l=u-72-2*h;r=38-l
    for a in product(*[range(max(l,v-29+h),min(16+h,v-r)+1)for v in q]):
       if sum(a)!=u:continue
       b=tuple(v-w for v,w in zip(q,a))
       if any(sum(w)+32-H>=130 and (H,tuple(sorted(w)))not in ok for w,H in [(a,h),(b,13-h)]):continue
       gap=tuple((s-l,t-r)for s,t in zip(a,b))
       yield h,u,a,b,gap
if __name__=='__main__':
 for k in quota:
    vals=list(modes(k))
    print(k,len(vals),Counter((h,u,min(max(z)for z in g),sum(max(z)<=2 for z in g))for h,u,a,b,g in vals))
    print(sorted(set((h,u,tuple(sorted(g)))for h,u,a,b,g in vals if all(max(z)>=3 for z in g))))
