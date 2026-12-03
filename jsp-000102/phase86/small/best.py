from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'seven'))
from sweep import P,gzip,json,run,geo,build,tempfile
from finish import words
import fuse
import inspect,sweep
env=vars(sweep).copy()
exec(inspect.getsource(sweep.run).replace("FIRST_FIT='1'","FILL='1'"),env)
run=env['run']
plans=[[24000000,24,style,q]for style,q in [(3,4),(2,2),(0,0),(1,3),(2,4),(3,2)]]
def main(w,t):
    exe=build(t,'quick')
    fuse.make(t);exe=t/'fused'
    p=json.load(gzip.open(D/'deep.gz'))
    assert p['words']==geo.sha(str(w).encode())
    rows=p['checked'][-1][-1]
    trace=[]
    for cfg in plans:
        if not rows:break
        val=run(exe,w,rows,cfg)
        rows=val['checked'][-1]
        print(cfg,len(rows),val['cpu'],flush=True)
        trace.append(val)
    f=D/'best.gz'
    out=dict(words=geo.sha(str(w).encode()),checked=[r['checked']for r in trace],cpu=sum(r['cpu']for r in trace))
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
    else:assert all(json.load(gzip.open(f))[k]==out[k]for k in ('checked','words'))
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as t:main(words(Path(sys.argv[1])),Path(t))
