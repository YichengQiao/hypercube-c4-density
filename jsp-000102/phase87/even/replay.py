"""Regenerate both opposite-face censuses and independent checks in an empty directory."""
from pathlib import Path
import subprocess,sys,tempfile
P=Path(__file__).resolve().parent
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    with tempfile.TemporaryDirectory()as td:
        for f in ['opp87','far','check','radius']:
            subprocess.run([sys.executable,'-B',P/(f+'.py'),td,*(['20']if f=='radius'else [])],check=True)
