"""Probe common edges and one round of compulsory sites for full pairs."""
from finish import *
def quick(E,ban=frozenset()):
 e={p for p in E if not set(p)&ban}
 s,_=independent(e,6,0)
 r,_=independent(e,6,1)
 return len(s)-len(ban),s&r-ban
def reject(X,Y,Z,r,s,fix):
 e=[X&Y,X&Z[0],Y&Z[1]]
 m,force=quick(e[0])
 if m<38:return 1
 caps=[m,64-r,64-s]
 force=[force if m==38 else set(),set(),set()]
 if r+s==43:
    for t in (1,2):
       n,force[t]=quick(e[t]);assert n==caps[t]
 if fix&force[0]&force[1]&force[2]:return 2
 for t in range(3):
    ban=fix&force[(t+1)%3]&force[(t+2)%3]
    if ban:caps[t]=quick(e[t],ban)[0]
 if caps[0]<38 or caps[1]+caps[2]<85:return 3
 return 0
def run(k,d):
 t=local.cpu();F=physical(k)
 z=json.load(gzip.open(HERE/f'list{k}-103.gz'))['checked']
 a=json.load(gzip.open(HERE/f'low{k}-large.json.gz'))['checked']['live']
 results=defaultdict(list)
 for i,r in enumerate(z['raw'].splitlines()):
    n,v,*g=map(int,r.split())
    results[n].append((i,physical_edges(g,z['orders'][n]),v))
 live=[];hist=Counter()
 for h,(_,j,b,_,_) in enumerate(a):
    A=[edges(split(F[j],b^s))for s in (0,1)]
    fix={r for r in range(64)if F[j]>>r&1}
    for (i,X,r),(l,Y,s)in product(results[2*h],results[2*h+1]):
       if r+s>43:continue
       v=reject(X,Y,A,r,s,fix)
       hist[str(v)]+=1
       if not v:live.append([h,i,l,r,s])
 check=dict(hist=dict(hist),live=live)
 f=HERE/f'join{k}.json.gz'
 print(hist,local.cpu()-t)
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=local.cpu()-t)).encode(),mtime=0))
 else:assert json.load(gzip.open(f))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
