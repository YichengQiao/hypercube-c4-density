"""Run the physical checks or also regenerate the entire matching exclusion."""
from pathlib import Path
import argparse
import subprocess
import sys

p=Path(__file__).resolve().parent
a=argparse.ArgumentParser()
a.add_argument('--full',action='store_true')
a.add_argument('--gallery',action='store_true')
opts=a.parse_args()
jobs=[['h11.py'],['audit.py']+(['--gallery'] if opts.gallery else [])]
if opts.full:jobs.extend([['run.py'],['joint.py'],['orbit.py'],['controls.py']])
for job in jobs:
    subprocess.run([sys.executable,'-B',*job],cwd=p,check=True)

