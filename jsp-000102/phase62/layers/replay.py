"""Verify the physical controls and every certified five-axis board without a solver."""
import argparse,subprocess,sys
from pathlib import Path

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--walks',action='store_true',help='replay both heuristic walks, with g++ and Linux/WSL')
    a=p.parse_args();directory=Path(__file__).resolve().parent
    names=['audit.py','verify.py','nearby.py']
    if a.walks:names.extend(['search.py','allcaps.py'])
    for n in names:
        subprocess.run([sys.executable,'-B',str(directory/n)],cwd=directory,check=True)
