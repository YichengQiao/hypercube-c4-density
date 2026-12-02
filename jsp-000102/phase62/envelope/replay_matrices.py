"""Build the sparse refutation theorem and all selected integer certificates in a clean directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
from verify_dual import HERE,audit,coverage

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",default="lean")
    p.add_argument("--case",type=int);p.add_argument("--receipt",type=Path)
    args=p.parse_args();lean=shutil.which(args.lean) or str(Path(args.lean).resolve())
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "version 4.19.0," in version
    proofs=json.loads((HERE/"dual.json").read_bytes())
    coverage(proofs)
    tasks=range(24) if args.case is None else [args.case]
    out={"lean":version,"rows":{}}
    total=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="q8-envelope-") as tmp:
        temp=Path(tmp);env=dict(os.environ,LEAN_PATH=tmp)
        shutil.copyfile(HERE/"Farkas62.lean",temp/"Farkas62.lean")
        def lean_run(folder,flags):
            t=time.monotonic()
            r=subprocess.run([lean,"-j1","-DwarningAsError=true",*flags],cwd=folder,env=env,text=True,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if r.returncode:raise RuntimeError(r.stdout)
            return r.stdout.strip(),round(time.monotonic()-t,3)
        log,t=lean_run(temp,["-o","Farkas62.olean","Farkas62.lean"])
        out["generic"]={"output":log,"wall_s":t}
        for i in tasks:
            folder=temp/f"case{i:02}";stem=f"EnvelopeCase{i:02}"
            audit(proofs[i],folder,i)
            log,t=lean_run(folder,["-o",str(temp/(stem+".olean")),str((folder/(stem+".lean")).resolve())])
            assert stem+".impossible" in log and "Lean.ofReduceBool" in log and "sorryAx" not in log
            out["rows"][str(i)]={"output":log,"wall_s":t,
                "sha256":{q.name:hashlib.sha256(q.read_bytes()).hexdigest() for q in folder.iterdir() if q.is_file()}}
            print(i,t,flush=True)
        if args.case is None:
            shutil.copyfile(HERE/"FourEdits62.lean",temp/"FourEdits62.lean")
            log,t=lean_run(temp,["FourEdits62.lean"])
            assert "FourEdits62.all_infeasible" in log and "Lean.ofReduceBool" in log and "sorryAx" not in log
            out["all_charts"]={"output":log,"wall_s":t}
    out["wall_s"]=round(time.monotonic()-total,3)
    if args.receipt:args.receipt.write_text(json.dumps(out,indent=2)+"\n")
    print(len(out["rows"]),"integer systems",out["wall_s"],"wall seconds")
if __name__=="__main__":main()
