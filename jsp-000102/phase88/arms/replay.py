"""Regenerate the full positive-column cover in a fresh directory."""
import sys,tempfile,subprocess as sp
from pathlib import Path
D=Path(__file__).resolve().parent
def work(t):
    def run(s,*a):
        sp.run([sys.executable,'-B',D/(s+'.py'),t,*a],check=True)
    for k in ['35','36','25','26','15','16','17']:
        run('geo',*k,*([]if k=='35'else ['--reuse']))
    for a in ['large','15','16','17']:
        run('solve',a)
        run('density',a,*([]if a=='large'else ['--reuse']))
        run('independent',a)
    run('sample')
    sp.run([sys.executable,'-B',D/'check.py'],check=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    with tempfile.TemporaryDirectory()as td:work(Path(td))
