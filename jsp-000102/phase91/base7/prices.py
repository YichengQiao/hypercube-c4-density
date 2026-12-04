"""Regenerate all restored prices at index 7."""
from pathlib import Path
import sys,math
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'restore'))
from try2 import *
from run2 import digest
f=P/'input.gz'
def get(d):
 x=json.load(gzip.open(f))['checked']
 assert x['F']==products(7)
 return inp(d,7,x)
def estimate(p):
 stats=[]
 for i,f0 in enumerate(p[-1]):
    h,r=engine.prepare_input(p,[i])
    q=[(max(p[0][j][5]),45-sum(x[6:10]))for j,x in r.items()]
    a=[sum(math.comb(k+4,4)for j,k in q if j==g)for g in (1,2)]
    stats.append([i,len(r),max(k for j,k in q),*a])
 return sorted(stats,key=lambda z:z[3]+2*z[4])
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as tmp:
    t=cpu();d=Path(tmp)
    if 'plans'not in sys.argv:
       x=screen(d,7,0,32)
       if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=x,cpu=cpu()-t)).encode(),mtime=0))
       else:assert json.load(gzip.open(f))['checked']==x
    p=get(d)
    z=estimate(p)
    print(z,cpu()-t)
    path=P/'plans.json'
    if '--record'in sys.argv:path.write_text(json.dumps(z)+'\n')
    else:assert json.loads(path.read_text())==z
