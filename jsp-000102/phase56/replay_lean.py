"""Lock source bytes and build every local Lean module in an empty temporary checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
DIRECTORIES = ("formal", "decision-a", "ledger", "ledger-control", "profile")
LOCK = HERE / "proof-lock.json"
SAMPLES = ("formal/lean-toolchain", "formal/Minamoto-LICENSE.txt",
           "formal/generate_pair.py", "formal/A-one-square.edges", "layers-a/pool-299-0.edges",
           "ledger-control/control.py", "ledger-control/control.json", "ledger-control/row353-control.edges",
           "ledger/remaining.txt.gz", "profile-audit/check.py", "profile-audit/result.json",
           "profile/batch-input.json", "profile/catalogue.py")

def inputs():
    files = [p for name in DIRECTORIES for p in (HERE/name).rglob("*.lean")]
    if len({p.stem for p in files}) != len(files):
        raise ValueError("Lean module names must be unique")
    required = sorted([p.relative_to(HERE).as_posix() for p in files] + list(SAMPLES))
    return {name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in required}

def order(paths):
    modules={p.stem:p for p in paths}
    available={"Std","Init","Lean"}
    result=[]
    while modules:
        for name,p in sorted(modules.items()):
            dep={x for row in re.findall(r"^import\s+([^\n]+)", p.read_text(encoding="utf-8"),re.M) for x in row.split()}
            if dep <= available:
                result.append(p)
                available.add(name)
                del modules[name]
                break
        else:
            raise ValueError("Missing or cyclic Lean dependencies: "+str(sorted(modules)))
    return result

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean",default="lean")
    ap.add_argument("--write-lock",action="store_true",help="maintainer only: pin current sources and inputs")
    ap.add_argument("--log",type=Path)
    args=ap.parse_args()
    current=inputs()
    if args.write_lock:
        LOCK.write_bytes((json.dumps({"lean":"4.19.0","dependencies":"Lean standard distribution only","sha256":current},indent=2)+"\n").encode())
        return
    manifest=json.loads(LOCK.read_bytes())
    if current!=manifest["sha256"]: raise ValueError("Sources or locked certificate inputs differ")
    lean=shutil.which(args.lean)
    if not lean: raise SystemExit("Lean 4.19.0 executable required")
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    if "version 4.19.0," not in version:raise ValueError(version)
    begin=time.monotonic()
    logs=[version,f"{len(current)} pinned files verified (SHA-256).","Clean checkout; library search path contains only freshly compiled project modules and the standard distribution."]
    paths=order([HERE/name for name in current if name.endswith(".lean")])
    with tempfile.TemporaryDirectory(prefix="q8-proof-build-") as tmp:
        sandbox=Path(tmp); src=sandbox/"src"; out=sandbox/"oleans"; src.mkdir();out.mkdir()
        for p in paths:shutil.copyfile(p,src/p.name)
        env=dict(os.environ,LEAN_PATH=str(out))
        env.pop("LEAN_SRC_PATH",None)
        for p in paths:
            t=time.monotonic()
            run=subprocess.run([lean,"-j1","-DwarningAsError=true","--root="+str(src),
                                "-o",str(out/(p.stem+".olean")),str(src/p.name)],
                               cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
            data=run.stdout.replace(str(src)+os.sep,"").strip()
            if run.returncode or "sorryAx" in data:raise RuntimeError(p.name+"\n"+data)
            logs.append(f"PASS {p.relative_to(HERE).as_posix()} ({time.monotonic()-t:.2f} wall seconds)")
            if data:logs.append(data)
            print(logs[-1],flush=True)
    logs.append(f"PASS all {len(paths)} modules. Total wall time {time.monotonic()-begin:.2f} seconds.")
    print(logs[-1])
    if args.log:args.log.write_bytes(("\n".join(logs)+"\n").encode())

if __name__=="__main__":main()
