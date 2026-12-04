"""Rectangle branching with capped status kept live."""
from join import *
def decide(E,fix,lim=50000):
 count=0
 @lru_cache(None)
 def query(i,r):return quick(E[i],r)
 def rec(a,b,c):
    nonlocal count
    count+=1
    if count>lim:return True
    bans=(a,b,c);one,two,three=[query(i,v)for i,v in enumerate(bans)]
    s,r=one[0]-38,two[0]+three[0]-85
    if min(s,r)<0:return False
    avail=fix-a-b-c
    if not avail:return True
    f=[v[1]if not u else set()for v,u in zip((one,two,three),(s,r,r))]
    raw=[v[1]for v in (one,two,three)]
    x=max(sorted(avail),key=lambda x:sum(x in g for g in f)*4+sum(x in g for g in raw))
    for t,V in enumerate(f):
       if x in V:continue
       if rec(*(z|{x}if h==t else z for h,z in enumerate(bans))):return True
    return False
 return rec(*[frozenset()]*3),count
def run(k,d):
 t=local.cpu();F=physical(k)
 z=json.load(gzip.open(HERE/f'list{k}-103.gz'))['checked']
 a=json.load(gzip.open(HERE/f'low{k}-large.json.gz'))['checked']['live']
 pre=json.load(gzip.open(HERE/f'join{k}.json.gz'))['checked']['live']
 lines=z['raw'].splitlines()
 def graph(i):
    n,v,*g=map(int,lines[i].split())
    return physical_edges(g,z['orders'][n])
 calls=[];live=[]
 for case,(h,i,l,r,s)in enumerate(pre):
    _,j,b,_,_=a[h]
    X,Y=graph(i),graph(l)
    fix={r for r in range(64)if F[j]>>r&1}
    E=[X&Y,X&edges(split(F[j],b)),Y&edges(split(F[j],b^1))]
    q,n=decide(E,fix,1000)
    calls.append(n)
    if q:live.append(case)
 check=dict(calls=calls,live=live)
 f=HERE/f'rect{k}.json'
 print(sum(calls),live,local.cpu()-t)
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=check,cpu=local.cpu()-t))+'\n')
 else:assert json.loads(f.read_text())['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
