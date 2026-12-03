"""Native release checks. Each process starts from the public checkout; no solver discovery is required for the main theorem."""
import argparse,json,os,resource,subprocess,sys,time
from pathlib import Path
D=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);p.add_argument('--extended',action='store_true');a=p.parse_args()
    jobs=[('controls','../phase66/native.py',[]),('small catalogue columns','joint/catalogues.py',[]),
          ('53-coordinate constructions','construction/h11.py',[]),('245 enumeration','eleven/general.py',['--total','245']),
          ('labelled half-pairs','joint/at245.py',[]),('marked isometries','joint/orbits.py',[]),('355 physical proofs','eleven/replay.py',[]),
          ('five-hole price','cuts/inputs.py',[]),('52-coordinate construction','next12/witness.py',[]),
          ('249 enumeration','next12/slices.py',[]),('independent 249 enumeration','next12/cut_audit.py',[]),
          ('three physical proofs','next12/terminal.py',[]),('38 alternate physical proofs','next12/labelled.py',[])]
    if a.extended:jobs += [('all 246 quotas','eleven/general.py',[]),('246 unquotiented checks','joint/unrestricted.py',[]),
        ('balanced boards','cuts/last.py',[]),('signed cuts against periods','cuts/periods.py',[]),
        ('291 rooted placements','root1/replay.py',[]),('restricted matching','construction/replay.py',['--full'])]
    steps=[]
    for title,path,argv in jobs:
        script=(D/path).resolve();t=time.monotonic();c=resource.getrusage(resource.RUSAGE_CHILDREN)
        run=subprocess.run([sys.executable,'-B',str(script),*argv],cwd=script.parent,capture_output=True,text=True,
            env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1','OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
        if run.returncode:raise RuntimeError(title+'\n'+run.stdout+'\n'+run.stderr)
        v=resource.getrusage(resource.RUSAGE_CHILDREN)
        steps.append(dict(task=title,cpu_s=round(v.ru_utime+v.ru_stime-c.ru_utime-c.ru_stime,4),
            wall_s=round(time.monotonic()-t,4),peak_child_kib=v.ru_maxrss,output=run.stdout.strip()))
        print(title,steps[-1]['cpu_s'],flush=True)
    if a.receipt:a.receipt.write_text(json.dumps(dict(cpu_s=round(sum(x['cpu_s'] for x in steps),3),steps=steps),indent=1)+'\n')
if __name__=='__main__':main()
