"""Offline replay in an empty directory, using pinned public source bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time
import zipfile

D = Path(__file__).resolve().parent
ROOT = D.parents[1]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--receipt',type=Path)
    args=p.parse_args()
    lock=json.loads((D/'native-sources.json').read_bytes())
    logs=[]
    with tempfile.TemporaryDirectory(prefix='cube66-') as tmp:
        top=Path(tmp);j=top/'jsp-000102';work=j/'phase66'
        for rel,digest in lock.items():
            data=(ROOT/rel).read_bytes()
            assert hashlib.sha256(data).hexdigest()==digest,rel
            output=top/rel;output.parent.mkdir(parents=True,exist_ok=True);output.write_bytes(data)
        with zipfile.ZipFile(j/'phase65/ledger53.zip') as z:z.extractall(j)
        jobs=[
            ('phase53 ledger',j/'phase53/finite/replay.py',['--ledger']),
            ('original 682',top/'verification/verify.py',[str(top/'verification/q8_odd_square_682.json'),'--edges','682']),
            ('negative controls',top/'verification/check_tests.py',[]),
            ('A model and all Q3 cases',j/'phase56/decision-a/audit.py',[]),
            ('all character masks and control',work/'characters/audit.py',[]),
            ('448 physical prices',work/'global/proof.py',[]),
            ('independent 448 including all eight exceptional axes',work/'audit448/check.py',[]),
        ]
        for name,script,argv in jobs:
            start=time.monotonic();before=resource.getrusage(resource.RUSAGE_CHILDREN)
            q=subprocess.run([sys.executable,'-B',str(script),*argv],cwd=script.parent,
                             capture_output=True,text=True,env=dict(os.environ,OPENBLAS_NUM_THREADS='1'))
            if q.returncode:raise RuntimeError(name+'\n'+q.stdout+'\n'+q.stderr)
            after=resource.getrusage(resource.RUSAGE_CHILDREN)
            out=q.stdout.strip()
            if name=='phase53 ledger':assert 'remaining distance >=2 3521' in out
            if name=='original 682':assert json.loads(out)['accepted']
            elapsed=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime
            logs.append(dict(step=name,wall_s=round(time.monotonic()-start,4),cpu_s=round(elapsed,4),
                             cumulative_child_peak_kib=after.ru_maxrss,stdout=out))
            print(name,logs[-1]['cpu_s'],flush=True)
    if args.receipt:
        args.receipt.write_text(json.dumps(dict(total_cpu_s=round(sum(s['cpu_s'] for s in logs),4),steps=logs),indent=1)+'\n')

if __name__=='__main__':main()
