"""The sole spectrum 8 row without a two-deficit cut."""
from active import *
q=(20,20,20,21,20,26)
def inputs(d):
 B,C,U,V,L,G,T=load(8,d)
 assert V[59][0]==q and V[59][1]==(21,21,21,21,23,25)
 prices=defaultdict(dict)
 for line in json.load(gzip.open(HERE/'deep8.gz'))['checked']['data'].splitlines():
    r=tuple(map(int,line.split()))
    prices[r[:5]][r[5:10]]=32-r[10]
 R=[tuple(map(int,r.split()))for r in json.load(gzip.open(HERE/'prices8.gz'))['roots'].splitlines()]
 I={x:i for i,x in enumerate(B)}
 F=physical(8)
 groups=defaultdict(list)
 for i,j,b,x,y in json.load(gzip.open(HERE/'exact8-small.json.gz'))['checked']['live']:
    if i==59:groups[tuple(split(F[j],b))].append((j,b,y))
 def active(j,b,p,t,x):
    z=R[20*j+4*p+2*b+t]
    canonical=tuple(x[z[5:10].index(a)] for a in range(5))
    g=tuple(z[i].bit_count()for i in z[5:10])
    lo=32-U(x,g)
    if x in I:lo=max(lo,int(T[j,p,b,t,I[x]]))
    return max(lo,prices[z[:5]].get(canonical,0))
 out=[]
 for w,rs in groups.items():
    j,b,_=rs[0]
    high=43-min(r[-1]for r in rs)
    choices=[]
    for p in (0,1,2,4):
       cols=omit(q,p)
       ways=[]
       for x in B:
          if gap(x)>1:continue
          y=tuple(a-h for a,h in zip(cols,x))
          assert gap(x)+gap(y)==3
          if gap(y)==2 and y not in I:continue
          if max(y[:4])>24-y[4]:continue
          if U(x,y)<20:continue
          for a,c in ((x,y),(y,x)):
             l=active(j,b,p,0,a);r=active(j,b,p,1,c)
             if l+r<=high:ways.append((a,c,l,r))
       if not ways:break
       choices.append((p,ways))
    else:
       low=max(min(x+y for a,c,x,y in ways)for p,ways in choices)
       out.append((rs,low,high,choices))
 return out
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as t:
    out=inputs(Path(t))
    print(len(out),Counter((m,n)for v,m,n,o in out))
    print(Counter(min(sum(gap(a)==3 or gap(c)==3 for a,c,*_ in ways)for p,ways in o)for v,m,n,o in out))
