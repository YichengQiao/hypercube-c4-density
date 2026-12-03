"""Portable witness and integer-certificate replay. The full gallery search is optional."""
import argparse
from pathlib import Path
import subprocess
import sys
HERE=Path(__file__).resolve().parent
def main():
    parser=argparse.ArgumentParser();parser.add_argument("--full",action="store_true")
    args=parser.parse_args()
    commands=[["verify.py"],["dual_audit.py"],["fibres.py"],["exact2.py"],
              ["columns.py","--rank","5","--nodes","1000"]]
    if args.full:commands+=[["search.py"],["independent.py"]]
    for c in commands:subprocess.run([sys.executable,"-B",*c],cwd=HERE,check=True)
if __name__=="__main__":main()
