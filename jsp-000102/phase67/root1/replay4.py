"""Second tranche only. All deductions used to remove physical row 536452 are recomputed."""
from pathlib import Path
import subprocess as sp,sys,time
D=Path(__file__).resolve().parent
for args in (['pairs4.py'],['pairs4.py','--tree'],['force4.py'],['deeper4.py'],['after4.py']):
    t=time.monotonic();sp.run([sys.executable,'-B',*args],cwd=D,check=True)
    print('replayed',args,round(time.monotonic()-t,3),'wall s',flush=True)
