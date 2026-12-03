"""Replay the catalogue reductions and physical controls from the public tree."""
import argparse
import json
from pathlib import Path
import sys

D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--receipt',type=Path)
    ap.add_argument('--full',action='store_true',help='also repeat the earlier four-eight matching proof and legacy controls')
    args=ap.parse_args()
    jobs=[]
    if args.full:
        jobs.extend([('legacy','../phase66/native.py'),('matching','../phase69/matching/replay.py','--full')])
    for m in ['39','40','41']:
        for cmd in ['scan','quota']:
            jobs.append(('prior',f'../phase69/middle/{cmd}.py',m))
    jobs.extend([('current',s)for s in (
        'near/near.py','balanced.py','near/audit.py','tables.py','four/rebuild.py',
        'four/audit.py','four/control.py','four/prove.py','decision.py')])
    jobs.append(('current','deg/replay.py','--full'))
    rows=[execute(job,D,None)for job in jobs]
    result=dict(python=sys.version,steps=rows,cpu_s=round(sum(r['cpu_s'] for r in rows),3))
    print(len(rows),'completed jobs',result['cpu_s'])
    if args.receipt:
        args.receipt.write_text(json.dumps(result,indent=1)+'\n')


if __name__=='__main__':
    main()
