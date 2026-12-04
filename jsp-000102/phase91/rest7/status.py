"""Cross-check credited row counts and source dependencies independently."""
from pathlib import Path
import json,gzip,sys,hashlib
W=Path(__file__).resolve().parent
def facts():
 labels=set();nrows=steps=caps=peak=0;cost=0.;pending={}
 ref=W/'summary.json'
 plans=json.loads(ref.read_text()) if ref.exists() else None
 for code in range(32):
    files=sorted(W.glob(f'b{code}-*.gz'))
    if not files:continue
    assert code not in(2,6,8,10,12,27)
    r={}
    for f in files:
       z=json.load(gzip.open(f));rows=z['checked']['rows']
       peak=max(peak,z['peak_kib']);cost+=z['cpu']
       assert not z['checked']['rc'] and z['ids']==[v[0]for v in rows]
       for j,b,c,k,y in rows:
          assert r.get(j,2)==2 and y in(0,1,2)
          r[j]=y
          steps+=k;caps+=int(y==2)
    nrows+=sum(s==0 for s in r.values())
    if plans:
       p=plans[str(code)]
       assert sorted(p['batches'])==[f.name for f in files]
       assert sum(v==0 for v in r.values())==p['arrays']-len(p['pending'])
       if p['pending']:pending[str(code)]=len(p['pending'])
       else:labels.add(code)
    else:print(code,len(files),len(r),sum(y!=0 for y in r.values()))
 modules=['base2/model.py','base2/vector.inc','base2/wide.py','base7/prices.py','base7/solve.py',
          'restore/try2.py','six2/run2.py','six7/groups.py','rest7/solve7.py']
 locks={m:hashlib.sha256((W.parent/m).read_bytes().replace(b'\r\n',b'\n')).hexdigest()for m in modules}
 n=len(labels)*741
 out=dict(excluded_bases=sorted(labels),excluded_opposites=n,excluded_arrays=nrows,
    untested_or_incomplete=sorted(set(range(32))-{2,6,8,10,12,27}-labels),partial=pending,
    worker_cpu=cost,peak_kib=peak,steps=steps,caps=caps,locks=locks)
 logs=json.loads((W/'invocations.json').read_text())
 out.update(invocation_cpu=round(sum(row['cpu']for row in logs),6),
            failed_subprocesses=sum(len(row['uncredited'])for row in logs),
            failed_cpu=round(sum(sum(row['uncredited'])for row in logs),6))
 print({k:v for k,v in out.items()if k!='locks'})
 if plans:
    assert out['worker_cpu']+out['failed_cpu']<out['invocation_cpu']
    f=W/'report.json'
    if '--record'in sys.argv:f.write_text(json.dumps(out,indent=2)+'\n')
    else:assert out==json.loads(f.read_text())
if __name__=='__main__':
 if not __debug__:raise ValueError
 facts()
