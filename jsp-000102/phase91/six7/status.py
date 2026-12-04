"""Summarize stored array IDs and unresolved work independently of the native runner."""
import json,gzip,hashlib,sys,collections
from pathlib import Path
P=Path(__file__).resolve().parent
def sha(data):return hashlib.sha256(data).hexdigest()
def go():
 pre=json.load(gzip.open(P/'pre.gz'));sc=json.load(gzip.open(P/'screen.gz'));ps=json.load(gzip.open(P/'plans.gz'))
 f=pre['checked']['far'];s=sc['checked'];plans=ps['checked']
 assert sorted(i for p in plans.values()for i in p['ids'])==list(range(384))
 assert len(plans)==147
 assert s['stats']['output']==sha(s['active'].encode())
 active={}
 for line in s['active'].splitlines():
    i,*r=map(int,line.split())
    active[i]=set(r);assert len(r)==len(active[i])
 logs={};steps=cost=peak=capped=labels=arrays=0;unresolved={}
 for i,r in plans.items():
    domain=set().union(*(active[x]for x in r['ids']))
    assert len(domain)==r['arrays']
    todo=domain.copy()
    for path in sorted(P.glob('t'+i+'-*.json.gz')):
       u=json.load(gzip.open(path));z=u['checked']
       assert z['rc']==0 and u['ids']==[v[0]for v in z['rows']]
       for a,b,c,n,y in z['rows']:
          assert a in todo and y in(0,1,2) and (y==2)==(n>z['limit'])
          if not y:todo.remove(a)
          capped+=y==2
          steps+=n
       cost+=u['cpu'];peak=max(peak,u['peak_kib']);logs[path.name]=sha(path.read_bytes())
    arrays+=len(domain)-len(todo)
    if todo:unresolved[i]=len(todo)
    else:labels+=len(r['ids'])
 out=dict(first=sum(s['stats']['prior']),second=sum(map(len,active.values())),
          arrays=sum(r['arrays']for r in plans.values()),closed=arrays,capped=capped,
          labels=labels,groups=147-len(unresolved),remaining=unresolved,batches=len(logs),
          sha256=sha(json.dumps(logs,sort_keys=True).encode()),steps=steps,cpu=cost,
          pre_cpu=pre['cpu']+sc['cpu']+ps['cpu'],peak_kib=peak)
 print({k:v for k,v in out.items()if k!='remaining'})
 path=P/'summary.json'
 if '--record'in sys.argv:path.write_text(json.dumps(out,indent=2)+'\n')
 elif path.exists():assert json.loads(path.read_text())==out
if __name__=='__main__':
 if not __debug__:raise ValueError
 go()
