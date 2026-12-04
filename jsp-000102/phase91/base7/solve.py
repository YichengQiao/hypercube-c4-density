"""Resolve a chosen subset of restored bases; leave all pending IDs explicit."""
from prices import *
import argparse
from search import sweep
def setup(d):
 p=get(d)
 for a in p[4]:
    for j in list(a):
       b=p[0][j][4]
       if min(b[0]+b[2],b[1]+b[3])!=6:del a[j]
 return p
def run(d):
 t=cpu()
 cmd=argparse.ArgumentParser()
 cmd.add_argument('codes',nargs='*',type=int)
 for name in ('summary','record','split','retry'):cmd.add_argument('--'+name,action='store_true')
 cmd.add_argument('--cpu',type=int,default=150)
 cmd.add_argument('--limit',type=int,default=200000000)
 a=cmd.parse_args()
 assert not (a.record and a.summary)
 p=setup(d)
 src=source()
 if not a.summary:old.compile(d,src)
 tight.group();sweep.HERE=P
 pending=[]
 codes=a.codes or sorted(set(int(f.name.split('-')[0][1:])for f in P.glob('t*.json.gz')))
 for k in codes:
    ix=len(p[4][k])
    print('source',k,ix,flush=True)
    plan=dict(ids=[k],arrays=ix)
    if sweep.run(d,p,plan,k,src,a,t):pending.append(k)
 print('cpu',cpu()-t,'pending among selected bases',pending)
 if not a.record:assert not pending
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as tmp:run(Path(tmp))
