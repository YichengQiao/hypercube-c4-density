"""Replay the geometric and certificate components in the public checkout, without a solver search."""
import argparse,json,os,resource,subprocess,sys,time
from pathlib import Path
D=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true',help='regenerate orbit lists, bounded trees and construction shells')
    p.add_argument('--lean',type=Path,help='also verify the eight terminal LRAT proofs')
    p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    extra=['--full'] if a.full else []
    lean=['--lean',str(a.lean.resolve())] if a.lean else []
    jobs=[('global/'+n,[]) for n in ['front446.py','pool.py','residual.py','audit446.py','final446.py']]
    jobs+= [('construction/capacity_lean.py',[]),('construction/replay.py',extra),
            ('audit448/render.py',[]),('audit448/totals_data.py',[]),
            ('affine/replay.py',extra+lean),('single/replay.py',[])]
    if lean:jobs.append(('single/lean.py',lean))
    jobs.append(('single/after.py',[]))
    logs=[]
    for rel,args in jobs:
        t=time.monotonic();before=resource.getrusage(resource.RUSAGE_CHILDREN)
        path=D/rel
        run=subprocess.run([sys.executable,'-B',str(path),*args],cwd=path.parent,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1'),
                           text=True,capture_output=True)
        if run.returncode:raise RuntimeError(rel+'\n'+run.stdout+'\n'+run.stderr)
        after=resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime
        logs.append(dict(step=rel,cpu_s=round(cpu,4),wall_s=round(time.monotonic()-t,4),stdout=run.stdout.strip()))
        print(rel,logs[-1]['cpu_s'],flush=True)
        if a.receipt:a.receipt.write_text(json.dumps(dict(complete=len(jobs)==len(logs),full=a.full,
                    cpu_s=round(sum(v['cpu_s'] for v in logs),4),steps=logs),indent=1)+'\n')
if __name__=='__main__':main()
