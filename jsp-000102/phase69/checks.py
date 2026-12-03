"""Read-only full native replay. Optionally capture logs and process-tree resource costs.
Absolute paths under the workspace are displayed relative to the project root.
"""
import argparse, hashlib, json, os, resource, subprocess, sys, tempfile, time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parent
JOBS=[
    ('matching','matching/replay.py','--full'),
    ('legacy','../phase66/native.py'),
    ('quarter','quarter/graphs.py'),
    ('near248','near248/sections.py'),
    ('near248','near248/cut_audit.py'),
    ('near248','near248/classes.py'),
    ('near248','near248/physical.py','--cap','1','--budget','10000'),
    ('near248','near248/even.py'),
    ('near248','near248/gauges.py'),
    ('near248','near248/shapes.py'),
    ('near248','near248/lean_source.py'),
    ('near248','near248/closure.py'),
    ('middle','middle/replay.py','--full'),
    ('full248','full248/extend.py','--hashes'),
    ('quadrants','quadrants/full_a.py'),
    ('quadrants','quadrants/full_a.py','--sharp'),
    ('thin2','thin2/check.py'),
    ('thin2','thin2/witness.py'),
    ('thin2','thin2/generate.py'),
    ('twins','twins/trial.py'),
    ('overlap3','overlap3/marked.py'),
    ('overlap3','overlap3/interface.py','--budget','4000','--no-stop'),
    ('overlap3','overlap3/interface.py','--crossing','40','--special','--budget','5000'),
]

def execute(job,root,extra):
    group,rel,*args=job; script=(root/rel).resolve()
    env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1','OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'}
    if extra:env['PYTHONPATH']=str(extra.resolve())+os.pathsep+env.get('PYTHONPATH','')
    key=[str(script.relative_to(root.parent)),*args]
    print('checking',*key,flush=True)
    with tempfile.TemporaryDirectory(prefix='cube69-native-') as t:
        if group=='legacy':args.extend(['--receipt',str(Path(t)/'legacy.json')])
        start=time.monotonic(); b=resource.getrusage(resource.RUSAGE_CHILDREN)
        r=subprocess.run([sys.executable,'-B',script,*args],cwd=script.parent,env=env,capture_output=True,text=True)
        end=time.monotonic();a=resource.getrusage(resource.RUSAGE_CHILDREN)
        if r.returncode:raise RuntimeError(' '.join(key)+'\n'+r.stdout+r.stderr)
        row=dict(group=group,command=key,script_sha256=hashlib.sha256(script.read_bytes()).hexdigest(),
            exit_code=r.returncode,wall_s=round(end-start,3),
            cpu_s=round(a.ru_utime-b.ru_utime+a.ru_stime-b.ru_stime,3),
            cumulative_peak_child_kib=a.ru_maxrss,
            stdout=r.stdout.strip().replace(str(root.parents[1])+'/', ''),
            stderr=r.stderr.strip().replace(str(root.parents[1])+'/', ''))
        if group=='legacy':row['nested']=json.loads((Path(t)/'legacy.json').read_bytes())
        print('verified',row['cpu_s'],'CPU s',flush=True)
        return row

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--group',choices=sorted({j[0] for j in JOBS}),action='append')
    ap.add_argument('--pysat-path',type=Path);ap.add_argument('--receipt',type=Path)
    ap.add_argument('--resume',action='store_true',
        help='Complete an interrupted receipt; rerun changed entry scripts. Use a fresh run after changing evidence or dependencies.')
    args=ap.parse_args();steps=[]
    if args.resume:
        if not args.receipt:ap.error('--resume needs --receipt')
        for s in json.loads(args.receipt.read_bytes())['steps']:
            actual=hashlib.sha256((J/s['command'][0]).read_bytes()).hexdigest()
            if s['exit_code']==0 and s['script_sha256']==actual:steps.append(s)
            else:print('discarding stale entry',*s['command'],flush=True)
    for job in JOBS:
        if args.group and job[0] not in args.group:continue
        k=[str((D/job[1]).resolve().relative_to(J)),*job[2:]]
        if args.resume and any(s['command']==k for s in steps):continue
        steps.append(execute(job,D,args.pysat_path))
        stats=dict(total_cpu_s=round(sum(s['cpu_s'] for s in steps),3),sum_wall_s=round(sum(s['wall_s'] for s in steps),3),
            max_child_kib=max(s['cumulative_peak_child_kib'] for s in steps))
        if args.receipt:args.receipt.write_text(json.dumps(dict(python=sys.version,usage=stats,steps=steps),indent=1)+'\n')
    print('successful native jobs',len(steps),flush=True)

if __name__=='__main__':main()

