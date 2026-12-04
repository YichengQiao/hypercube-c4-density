"""Keep all cuts with nonnegative affine deficit at most two."""
from split import *
import tempfile,subprocess as sp
sys.path.insert(0,str(ROOT/'phase87/q1'))
import prep,ledger,local
from functools import lru_cache
from collections import defaultdict
def omit(q,i):return q[:i]+q[i+1:]
def gap(q):return 68-2*q[4]-sum(q[:4])
def extra():
 out={(9,9,9,9,15)}
 for n,z,_ in json.loads((ROOT/'phase63/nextfaces/high-five.json').read_text()):
    q=tuple((z>>(16*i)&65535).bit_count()for i in range(5))
    assert sum(q)==n
    for i,h in enumerate(q):
       if (h,n)in [(11,55),(10,56)]:out.update((*a,h)for a in permutations(omit(q,i)))
 return out
def links(d):
 table=json.load(gzip.open(ROOT/'phase85/q5/tables.json.gz'))
 for k,v in table.items():(d/k).write_text(v)
 cap,_,book,_=ledger.build(d)
 book.extend(sorted(extra()))
 assert all(gap(x)in(0,1,2)for x in book)
 cost={}
 files=[table[name]for name in ('l0','l1','a2','a3')]
 for folder in ['phase87/q1','phase88/q4']:
    files.append(json.load(gzip.open(ROOT/folder/'prices.json.gz'))['extra'])
 for rows in files:
    for line in rows.splitlines():
       r=tuple(map(int,line.split()))
       for x,y in [(r[:5],r[5:10]),(r[5:10],r[:5])]:
          key=prep.key(x,y)
          cost[key]=max(cost.get(key,0),r[-1])
 @lru_cache(None)
 def upper(a,b):
    if a[4]+b[4]>28:return 95-sum(a[:4])-sum(b[:4])
    return min(cost.get(prep.key(a,b),32),cap(a,b))
 return book,upper,cap
def shape(k,d):
 book,up,cap=links(d)
 vals=list(modes(k))
 print('book',len(book),'cases',len(vals),flush=True)
 grid=defaultdict(list)
 for x,y in product(book,repeat=2):
    if gap(x)+gap(y)>2:continue
    w=tuple(a+b for a,b in zip(x,y))
    if w[-1]not in range(24,28):continue
    grid[w].append((x,y,up(x,y)))
 @lru_cache(None)
 def proj(q,i):
    return [(x,y)for x,y,h in grid[omit(q,i)]if h>=q[i]]
 out=[];planes={}
 for h,u,a,b,g in vals:
    A=(*a,32-h);B=(*b,19+h)
    cuts=[]
    for i,j in enumerate(g):
       L,R=[proj(q,i)if k<=2 else None for k,q in zip(j,[A,B])]
       if L==[]or R==[]:break
       if L is not None and R is not None:
          pairs=[(x,y,z,w)for x,y in L for z,w in R if up(x,z)+up(y,w)>=38]
          if not pairs:break
          cuts.append((i,pairs))
    else:
       out.append((A,B))
       planes[A,B]=cuts
 C=Counter((32-a[5],sum(a[:5]),len(planes[a,b]))for a,b in out)
 print(len(out),C, 'planes',sum(len(s)for a in planes.values()for i,s in a),flush=True)
 return book,cap,up,out,proj,planes
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:
    shape(9,Path(d))
