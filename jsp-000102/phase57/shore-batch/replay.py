"""Compile the batch certificate in a temporary module directory with Lean 4.19.0."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
PHASE=HERE.parent
SEARCH=(HERE,PHASE/"fixed-shore",PHASE.parent/"phase56/ledger")


def plan(module):
    order={}
    def visit(name):
        if name in order:
            return
        hits=[base/(name+".lean") for base in SEARCH if (base/(name+".lean")).is_file()]
        if len(hits)!=1:
            raise ValueError((name,hits))
        data=hits[0].read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^import\s+(\S+)",data,re.M):
            if dep not in ("Std","Lean") and not dep.startswith(("Std.","Lean.")):
                visit(dep)
        order[name]=hits[0]
    visit(module)
    return order


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--full-kernel",action="store_true",help="Slow. Kernel reduction on all 88 boards.")
    p.add_argument("--receipt",type=Path)
    opt=p.parse_args()
    lean=shutil.which(opt.lean) or str(Path(opt.lean).resolve())
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "version 4.19.0," in version
    target="BatchComplete" if opt.full_kernel else "BatchFast"
    sys.path.insert(0,str(PHASE/"cover"))
    spec=importlib.util.spec_from_file_location("lean_cost",PHASE/"cover/replay.py")
    helper=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    start=time.monotonic()
    result={}
    with tempfile.TemporaryDirectory(prefix="q8-shore-88-") as tmp:
        tmp=Path(tmp)
        for name,path in plan(target).items():
            shutil.copyfile(path,tmp/(name+".lean"))
            row=helper.call([lean,"-j1","-DwarningAsError=true","-o",name+".olean",name+".lean"],
                            tmp,dict(os.environ,LEAN_PATH=str(tmp)))
            result[name]={**row,"source_sha256":hashlib.sha256(path.read_bytes()).hexdigest()}
            print(name,row["wall_s"],row["output"],flush=True)
    out={"version":version,"target":target,"modules":result,"wall_s":round(time.monotonic()-start,3),
         "cpu_s":round(sum(r.get("cpu_s",0) for r in result.values()),3) if all("cpu_s" in r for r in result.values()) else None,
         "max_process_bytes":max(r.get("peak_bytes",0) for r in result.values()) if all("peak_bytes" in r for r in result.values()) else None}
    if opt.receipt:
        opt.receipt.write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
    print(out["target"],out["cpu_s"],out["wall_s"],out["max_process_bytes"])


if __name__=="__main__":
    main()
