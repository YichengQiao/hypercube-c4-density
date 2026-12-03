"""Re-enumerate the complete minimum-slack-one branch and both independent controls."""
import subprocess,sys,time
from pathlib import Path
D=Path(__file__).resolve().parent
commands=[
 ['audit.py'],
 ['run.py','pass1','--depth','10','--tol','9','--nodes','1200','--mixed','3'],
 ['run.py','pass2','--prior','pass1','--depth','18','--tol','11','--nodes','8500','--mixed','3'],
 ['run.py','pass3','--prior','pass1','pass2','--depth','28','--tol','12','--nodes','120000','--mixed','3'],
 ['sat.py'],['tally.py']]
t=time.monotonic()
for cmd in commands:subprocess.run([sys.executable,'-B',*cmd],check=True,cwd=D)
print('complete replay wall seconds',round(time.monotonic()-t,3))
