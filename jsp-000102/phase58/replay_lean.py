"""Rebuild the arbitrary-root cube inequalities and the finite physical type accounting from source in a new, otherwise empty directory."""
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
PREVIOUS = HERE.parent / "phase57"
OLD = HERE.parent / "phase56"
SOURCES = (HERE/"catalogue", HERE/"geometry", PREVIOUS/"physical", OLD/"ledger",
           OLD/"formal", OLD/"profile", OLD/"decision-a")
MODULES = ("GeneralRoots","ManifestCoverage")
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def plan(targets):
    ordered = {}
    def visit(name):
        if name in ordered:
            return
        hits = [p / (name+".lean") for p in SOURCES if (p / (name+".lean")).is_file()]
        if len(hits) != 1:
            raise ValueError((name,hits))
        path = hits[0]
        for dep in re.findall(r"^import\s+(\S+)",path.read_text(encoding="utf-8-sig"),re.M):
            if dep not in ("Std","Lean") and not dep.startswith(("Std.","Lean.")):
                visit(dep)
        ordered[name] = path
    for target in targets:
        visit(target)
    return ordered

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN","lean"))
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--lock", type=Path, default=HERE/"lean-lock.json")
    parser.add_argument("--write-lock", action="store_true")

    args = parser.parse_args()
    lean = shutil.which(args.lean) or str(Path(args.lean).resolve())
    targets = list(MODULES)
    ordered = plan(targets)
    manifest = {name:{"source":str(path.relative_to(HERE.parent)).replace("\\","/"),"sha256":sha(path)}
                for name,path in ordered.items()}
    if not args.write_lock:
        lock = json.loads(args.lock.read_bytes())
        assert all(lock[n]==entry for n,entry in manifest.items())
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "version 4.19.0," in version,version
    # The existing cross-platform metric helper only observes the newly launched process.
    import sys
    sys.path.insert(0,str(PREVIOUS/"cover"))
    import importlib.util
    spec=importlib.util.spec_from_file_location("cold_measure",PREVIOUS/"cover/replay.py")
    helper=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    report={"lean":version,"targets":targets,"modules":{}}
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="q8-catalogue58-") as td:
        tmp=Path(td)
        env=dict(os.environ,LEAN_PATH=td)
        for name,src in ordered.items():
            shutil.copyfile(src,tmp/(name+".lean"))
            compiled_hash=sha(tmp/(name+".lean"))
            if not args.write_lock: assert compiled_hash==manifest[name]["sha256"]
            rec=helper.call([lean,"-j1","-DwarningAsError=true","-o",name+".olean",name+".lean"],tmp,env)
            report["modules"][name]={**rec,"sha256":compiled_hash}
            print(name, rec["wall_s"], rec["output"],flush=True)
    report["wall_s"]=round(time.monotonic()-start,3)
    report["cpu_s"]=round(sum(r.get("cpu_s",0) for r in report["modules"].values()),3)
    report["peak_single_bytes"]=max(r.get("peak_bytes",0) for r in report["modules"].values())
    assert list(plan(targets))==list(ordered), "module dependencies changed during build"
    for n,path in ordered.items():
        assert report["modules"][n]["sha256"]==sha(path), "source changed during compilation: "+n
        manifest[n]["sha256"]=report["modules"][n]["sha256"]
    if args.write_lock:
        args.lock.write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf8")
    if args.receipt:
        args.receipt.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print("total",report["wall_s"],report["cpu_s"],report["peak_single_bytes"])
if __name__=="__main__":
    run()




