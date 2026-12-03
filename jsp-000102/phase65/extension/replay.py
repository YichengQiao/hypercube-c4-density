"""Replay the complete stage-65 fixed-layer study without writing to the source tree."""
from pathlib import Path
import argparse,os,subprocess as sp,sys,time
D=Path(__file__).resolve().parent
def replay(lean,quick):
    version=sp.check_output([sys.executable,'-c','import pysat;print(pysat.__version__)'],text=True).strip()
    print('python-sat',version,flush=True)
    cmds=[['extension.py'],['halves.py'],['hyperplane.py'],['more.py'],['independent.py'],['finalproof.py','--lean',str(Path(lean).resolve())]]
    if quick:cmds=[cmds[0],cmds[1],cmds[-1]]
    for cmd in cmds:
        t=time.monotonic();sp.run([sys.executable,'-B',*cmd],cwd=D,check=True)
        print('completed',cmd[0],round(time.monotonic()-t,3),'wall seconds',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--quick',action='store_true')
    a=p.parse_args();replay(a.lean,a.quick)
