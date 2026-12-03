"""Read-only replay from the phase-65 parent bundle. Add --full to rerun every finite split."""
import argparse,subprocess as sp,sys,time
from pathlib import Path
D=Path(__file__).resolve().parent
def run(full,lean):
    p=[sys.executable,'-B'];cmd=[]
    if full:
        cmd.extend([['canonical.py','5','6','7','8','10','11'],['canonical.py','0','1','2','3','4','9']])
        for n,rs in [(6,[0,2,9]),(3,[1]),(5,[3,4]),(4,[5,6,7,8,10,11])]:
            cmd.append(['pipeline.py',*map(str,rs),'--stop',str(n)])
    cmd.extend([['tally.py'],['audit.py'],['certify.py','4,3','6,2','8,2'],['certify.py','0,5','9,5','--strength','24']])
    if lean:cmd.append(['lean.py','--lean',str(Path(lean).resolve())])
    for c in cmd:
        t=time.monotonic();sp.run(p+c,cwd=D,check=True);print('checked',*c,'wall',round(time.monotonic()-t,3),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');p.add_argument('--lean');a=p.parse_args();run(a.full,a.lean)
