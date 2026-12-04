"""Read-only native replay. --full reruns every ledger and placement worker."""
from pathlib import Path
import gzip,hashlib,json,subprocess,sys,resource,time
P=Path(__file__).resolve().parent
def call(*args):
 print(' '.join(map(str,args)),flush=True)
 subprocess.run([sys.executable,'-B',*map(str,args)],cwd=P,check=True,stdout=subprocess.DEVNULL)
def go():
 t=time.process_time()
 full='--full'in sys.argv
 call('audit.py')
 jobs={}
 for k in (7,2):
    if full:
       for src in ('opposites','sets','radius'):call(src+'.py',k)
    for h in (False,True):
       mode='high'if h else 'rare'
       nm=f'{mode}{k}'
       arg=['rare.py',k,mode]
       if full:call(*arg,'pre')
       call(*arg,*([]if full else ['--summary']))
       files=sorted(f for f in P.glob('t*.json.gz')if int(f.name.split('-')[0][1:])//100==k+10*h)
       pre=json.load(gzip.open(P/f'{nm}.gz'))
       z=pre['checked']
       xs=[json.load(gzip.open(f))for f in files]
       rows=[r for x in xs for r in x['checked']['rows']]
       jobs[nm]=dict(labels=len(z['labels']),first=sum(z['stats']['prior']),
          screened=sum(len(line.split())-1 for line in z['active'].splitlines()),
          batches=len(files),closed=sum(r[-1]==0 for r in rows),
          initially_capped=sum(r[-1]==2 for r in rows),steps=sum(r[-2]for r in rows),
          pre_cpu=pre['cpu'],worker_cpu=sum(x['cpu']for x in xs),
          peak_kib=max(x['peak_kib']for x in xs))
       assert all(r[-1]!=1 for r in rows)
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 print(jobs,flush=True)
 f=P/'summary.json'
 if '--record'in sys.argv:
    f.write_text(json.dumps(dict(checked=jobs,full=full,cpu=time.process_time()-t+r.ru_utime+r.ru_stime,
            peak_kib=r.ru_maxrss),indent=2)+'\n')
 else:assert json.loads(f.read_text())['checked']==jobs
if __name__=='__main__':
 if not __debug__:raise ValueError
 go()
