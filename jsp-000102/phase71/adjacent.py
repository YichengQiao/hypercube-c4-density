"""Rebuild the necessary overlap and edge counts for a twelve- and a thirteen-hole cut."""
import argparse
import json
from pathlib import Path
import sys

D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--receipt',type=Path)
    args=p.parse_args()
    base=D.parent/'phase70'
    scripts=['adj/weak.py','adj/far.py','adj/audit.py','adj/project.py','adj/prove.py',
             'next/replay.py','next/extra/replay.py','last/fast.py','last/summary.py']
    steps=[execute(['adjacent',script],base,None)for script in scripts]
    result=dict(steps=steps,cpu_s=round(sum(r['cpu_s']for r in steps),3))
    if args.receipt:
        args.receipt.write_text(json.dumps(result,indent=1)+'\n')


if __name__=='__main__':
    main()
