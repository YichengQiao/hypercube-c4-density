"""CPU replay of profile-A board domains."""
import sys,time,tempfile,resource,json,subprocess as sp,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D/'loose'))
import check
if not __debug__:raise ValueError
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime+time.process_time()
t=time.monotonic()
rec=[]
with tempfile.TemporaryDirectory() as v:
    d=Path(v)
    check.main(d,False,False,True)
    for a,k in (check.cases[:-2] if '--early'in sys.argv else check.cases[-2:]):
        st=cpu()
        q=sp.run([sys.executable,'-B',D/'loose/opposite.py',d,d/'engine',str(a),str(k)],
          capture_output=True,check=True)
        ref=D/f'loose/o{a}-{k}.json.gz'
        if not ref.exists():
            assert (a,k)==(100,0) and not json.loads((D/'loose/ledger.json').read_bytes())[0][4]
            continue
        rec.append(dict(case=a,k=k,digest=hashlib.sha256(ref.read_bytes()).hexdigest(),cpu=cpu()-st,
                        output=q.stdout.decode()[-400:]))
        print(rec[-1],flush=True)
report=dict(rows=rec,cpu=cpu(),wall=time.monotonic()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
if '--record'in sys.argv:(D/('cpu-early.json' if '--early'in sys.argv else 'cpu-far.json')).write_text(json.dumps(report,indent=1)+'\n')
