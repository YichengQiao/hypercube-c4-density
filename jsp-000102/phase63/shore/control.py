"""Positive and negative proof-checker controls on satisfiable and contradictory inputs."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
from run import HERE,checker

def main():
    out={}
    with tempfile.TemporaryDirectory(prefix="shore63-control-") as t:
        wd=Path(t)
        out['checker_sha256']=checker(wd)
        (wd/'proof').write_bytes(b"0\n")
        for key,dimacs in (("contradiction",b"p cnf 1 2\n1 0\n-1 0\n"),("satisfiable",b"p cnf 1 1\n1 0\n")):
            (wd/'formula').write_bytes(dimacs)
            p=subprocess.run(["./check","formula","proof"],cwd=wd,capture_output=True)
            success=p.returncode==0 and b's VERIFIED' in p.stdout
            assert success==(key=='contradiction')
            out[key]=dict(verified=success,exit=p.returncode)
    return out
if __name__=="__main__":
    pa=argparse.ArgumentParser();pa.add_argument('--record',action='store_true');args=pa.parse_args()
    report=main();p=HERE/'control.json'
    if args.record:p.write_text(json.dumps(report,indent=2)+'\n')
    else:assert report==json.loads(p.read_bytes())
    print(report)

