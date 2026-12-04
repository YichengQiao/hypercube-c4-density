from swapped import *
from run2 import digest,sweep,SimpleNamespace,argparse,tight
import model
def plans(d):
 p=physical(d),physical_alt(d)
 plan={x[1]:x[0] for x in json.loads((P/'reading.json').read_text())}
 assert set(plan)==set(range(60)) and set(plan.values())=={0,1}
 return p,plan
def main(d,a):
 t=cpu()
 p,plan=plans(d)
 src=model.source();sweep.HERE=P
 if a.wide:
    import wide
    src=wide.source();sweep.source=model.source
 if not a.summary:old.compile(d,src)
 tight.group()
 open_=[]
 sharded={x[1]for x in json.loads((P/'reading.json').read_text())if x[4]>=6 or x[6]>25500}
 initial_split=a.split
 for i,o in plan.items():
    if i in (0,3,4) or a.ids and i not in a.ids:continue
    for b in (1,2):
       if a.record and cpu()-t>a.cpu-12:break
       q=list(p[o])
       q[4]=q[4].copy()
       q[4][i]={j:z for j,z in p[o][4][i].items() if max(q[0][j][5])==b}
       pl=dict(ids=[i],arrays=len(q[4][i]))
       a.split=initial_split or a.wide and i in sharded and b==2
       if sweep.run(d,q,pl,10*i+b,src,a,t):open_.append([i,b])
    if a.record and cpu()-t>a.cpu-12:break
 print('open among attempted',open_,'cpu',cpu()-t)
if __name__=='__main__':
 if not __debug__:raise ValueError
 p=argparse.ArgumentParser()
 p.add_argument('--ids',nargs='+',type=int)
 p.add_argument('--cpu',type=int,default=600)
 p.add_argument('--limit',type=int,default=750000000)
 for k in ['record','summary','retry','split','wide']:
    p.add_argument('--'+k,action='store_true')
 a=p.parse_args()
 with tempfile.TemporaryDirectory()as tmp:main(Path(tmp),a)
