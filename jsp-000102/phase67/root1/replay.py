"""Read-only verification. Each physical formula is regenerated and its individual DRAT is replayed in C."""
from tally import PARTS
from pathlib import Path
import argparse,subprocess,sys,time
ROOT=Path(__file__).resolve().parent
def run(lean,short):
    cmds=[['audit.py'],['tally.py']]
    if not short:
        for g,lo,hi,tol,b,prev in PARTS:
            cmds.append(['proof.py',*map(str,(g,lo,hi,tol,b))]+(['--prior',prev] if prev else []))
    if lean:cmds.append(['lean.py','--lean',str(Path(lean).resolve())])
    for row in cmds:
        t=time.monotonic();subprocess.run([sys.executable,'-B',*row],cwd=ROOT,check=True)
        print('replayed',row[0],round(time.monotonic()-t,3),'wall s',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean');p.add_argument('--short',action='store_true');a=p.parse_args();run(a.lean,a.short)
