"""Shared quota indexing plus two distinct readings of each 40-edge direction."""
import sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'phase86/batch'))
import focus
from run import cached,old,digest
from local import *
import local,ledger
Q={1:(40,41,43,44,51),3:(40,42,43,43,51)}
def swap(g):
 # Exchange ambient axes 1 and 2.
 def flip(x):
    return x^6 if bool(x&2)!=bool(x&4)else x
 z=0
 for a,b in enumerate((0,2,1,3,4,5,6)):
    for u in range(64):
       if g>>(a*64+u)&1:
          v=flip(u+((u>>a)<<a))
          j=(v%(1<<b))+(v>>(b+1)<<b)
          z|=1<<(64*b+j)
 return z
def words(kind=1):
 out=[]
 for r,f in json.load(gzip.open(ROOT/'phase84/spectrum/exact.json.gz'))[str(kind)]:
    for v in f:
       g=sum(w<<(64*a)for a,w in enumerate([x|y<<32 for x,y in zip(r[:6],r[6:])]+[v]))
       assert swap(swap(g))==g
       out.extend([g,swap(g)])
 return out
def prepare(d,kind):
 ledger.Q=Q[kind]
 for p,v in json.load(gzip.open(D/'tables.json.gz')).items():(d/p).write_text(v)
 cap,_,book,elig=ledger.build(d,True)
 return cap,book,elig,[old.chart(g)for g in words(kind)]
def key(a,b):return tuple(sorted(zip(a[:4],b[:4])))+((a[-1],b[-1]),)
axis=((0,1),(2,3),(0,2),(1,3))
def previous(d):
 L={}
 for i in (2,3):
    for row in (d/f'a{i}').read_text().splitlines():
       r=tuple(map(int,row.split()));x,y=r[:5],r[5:10]
       for k in [key(x,y),key(y,x)]:L[k]=max(L.get(k,0),r[-1])
 return L
def need(d,elig):
 L=previous(d)
 missing=[set(),set()]
 for row in elig:
    eps=row[5]
    for j,(a,b)in enumerate(axis):
       if eps[a]+eps[b]!=2:continue
       if eps[a]>eps[b]:a,b=b,a
       x,y=row[a],row[b]
       if key(x,y)not in L:missing[eps[a]].add((*x,*y,row[-1][j]))
 return missing
def modes(d,elig,extra):
 L=previous(d)
 for line in extra.splitlines():
    r=tuple(map(int,line.split()));x,y=r[:5],r[5:10]
    for k in [key(x,y),key(y,x)]:L[k]=max(L.get(k,0),r[-1])
 m=[]
 for r in elig:
    eps=r[5];C=tuple(L[key(r[a],r[b])]if eps[a]+eps[b]==2 else c for (a,b),c in zip(axis,r[6]))
    assert all(x<=y for x,y in zip(C,r[6]))
    if C[0]+C[1]>=38 and C[2]+C[3]>=40:m.append(r[:-1]+(C,))
 return m
def call(d,s,argv):
 t=cpu()
 raw=''.join(' '.join(map(str,r))+'\n'for r in s)
 x=sp.run([d/argv[0],*map(str,argv[1:])],input=raw,text=True,capture_output=True,check=True)
 print(argv,len(x.stdout.splitlines()),cpu()-t,flush=True)
 return x.stdout
def get(d,kind):
 cap,book,elig,cs=prepare(d,kind)
 missing=need(d,elig)
 print('missing',list(map(len,missing)),flush=True)
 if any(missing):local.build(d,'adjacent')
 extra=''.join(call(d,sorted(v),['adjacent',k,2-k])for k,v in enumerate(missing)if v)
 m=modes(d,elig,extra)
 local.build(d,'local')
 roots=call(d,[v for c,l in cs for v in c],['local',0])
 R=[tuple(map(int,s.split()))for s in roots.splitlines()]
 assert len(R)==4*len(cs)
 print('roots',len(set(r[:5] for r in R)),'modes',len(m),flush=True)
 local.build(d,'price')
 out=[]
 for g in range(3):
    ask=set()
    for j in range(4):
       q={v[j]for v in m if v[5][j]==g}
       for r in set(R[j::4]):
          f,p=r[:5],r[5:10]
          for y in q:
             x=tuple(y[p.index(i)]for i in range(5))
             ask.add((*f,*x,cap(x,tuple(w.bit_count()for w in f))))
    out.append(call(d,sorted(ask),['price',g]))
 return dict(roots=roots,extra=extra,prices=''.join(out))
def data(d,kind,tables):
 cap,book,elig,cs=prepare(d,kind)
 m=modes(d,elig,tables['extra'])
 B=defaultdict(dict)
 for line in tables['prices'].splitlines():
    r=tuple(map(int,line.split()));B[r[:5]][r[5:10]]=32-r[10]
 roots=[]
 for line in tables['roots'].splitlines():
    r=tuple(map(int,line.split()));p=r[5:10]
    roots.append({tuple(q[i]for i in p):v for q,v in B[r[:5]].items()})
 assert len(roots)==4*len(cs)
 return m,book,cs,[roots[i:i+4]for i in range(0,len(roots),4)]
def main(d):
 t=cpu();w=time.monotonic()
 x=get(d,1)
 f=HERE/'prices.json.gz'
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(x).encode(),mtime=0))
 else:assert x==json.load(gzip.open(f))
 print('cpu',cpu()-t,time.monotonic()-w)
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:main(Path(d))
