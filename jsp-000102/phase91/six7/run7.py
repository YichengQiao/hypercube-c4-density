"""Compute/verify the tight-neighbor screen and physical decisions."""
import argparse
from inputs import *
def prices(d):
 F,A=setup(d)
 x=read('pre.gz')
 assert x['groups']==A and x['far']==F
 return F,A,x['pre']
def screen(d):
 t=cpu()
 F,A,pre=prices(d)
 active,z=sieve.trial(d,7,pre)
 save('screen.gz',dict(stats=z,active=active.decode()),t)
def loadp(d):
 F,A,pre=prices(d);s=read('screen.gz')
 m,b,cs,L=data(d,7,pre)
 assert s['stats']['output']==digest(s['active'].encode()) and s['stats']['indices']==digest(repr(m).encode())
 pp=[]
 for i,line in enumerate(s['active'].splitlines()):
    l,*u=map(int,line.split());assert l==i
    pp.append({j:m[j][6][2:] for j in u})
 assert len(pp)==len(F)
 return (m,b,cs,L,pp,F),A
def plans(d):
 t=cpu();p,A=loadp(d)
 search.clusters=lambda _:iter(A)
 z=search.plans(p)
 assert sorted(i for plan in z.values()for i in plan['ids'])==list(range(384))
 print(len(z),sum(plan["arrays"] for plan in z.values()),sum(sum(plan["cost"]) for plan in z.values()),flush=True)
 print(list(z.items())[-5:])
 save('plans.gz',z,t)
def main(d):
 cmd=argparse.ArgumentParser()
 cmd.add_argument('codes',nargs='*',type=int)
 cmd.add_argument('--cpu',type=int,default=80)
 cmd.add_argument('--limit',type=int,default=200000000)
 cmd.add_argument('--part',type=int,choices=[0,1])
 for name in ('record','summary','split','retry','plans','screen'):
     cmd.add_argument('--'+name,action='store_true')
 a=cmd.parse_args()
 if a.screen:return screen(d)
 if a.plans:return plans(d)
 assert 0<a.limit<2**31-1 and not (a.record and a.summary)
 t=cpu();p,A=loadp(d)
 ps=read('plans.gz')
 assert sorted(v['ids'] for v in ps.values())==sorted(A)
 src=tight.source()
 if not a.summary:old.compile(d,src)
 tight.group()
 sweep.HERE=P
 pending=[]
 codes=a.codes or list(map(int,ps))
 if a.part is not None:codes=codes[::-1][a.part::2]
 for k in codes:
    plan=ps[str(k)]
    if a.record and cpu()-t>a.cpu-10:break
    if sweep.run(d,p,plan,k,src,a,t):pending.append(k)
 print('cpu',cpu()-t,'unresolved among visited',pending,flush=True)
 if not a.record:assert not pending
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as d:main(Path(d))
