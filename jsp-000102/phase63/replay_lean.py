"""Compile the physical statements and check the input lock in an empty directory."""
import argparse,hashlib,json,os,re,shutil,sys,tempfile,time,subprocess
from pathlib import Path
import importlib.util
D=Path(__file__).resolve().parent
J=D.parent
sys.path.insert(0,str(J/"phase57/cover"))
loader=importlib.util.spec_from_file_location("metric",J/"phase57/cover/replay.py")
metric=importlib.util.module_from_spec(loader);loader.loader.exec_module(metric)
targets=["DirectionProfile","Parallel63","Short63","Axioms63","Triple63"]
sources=[D/"transfer",D/"global",D/"localproof",J/"phase62/global",J/"phase61/monotone",J/"phase59/global",J/"phase56/formal"]
def order():
    files={}
    def visit(n):
        if n in files:return
        hits=[p/(n+".lean") for p in sources if (p/(n+".lean")).is_file()];assert len(hits)==1,(n,hits)
        p=hits[0]
        for m in re.findall(r"^import\s+(\S+)",p.read_text(encoding="utf8"),re.M):
            if not m.startswith(("Std","Lean")):visit(m)
        files[n]=p
    for n in targets:visit(n)
    return files
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--lean",default="lean");ap.add_argument("--write-lock",action="store_true");ap.add_argument("--receipt",type=Path);a=ap.parse_args()
    lean=shutil.which(a.lean) or str(Path(a.lean).resolve());version=subprocess.check_output([lean,"--version"],text=True).strip();assert "version 4.19.0," in version
    required=order();resources=[D/"transfer/charts.txt",D/"transfer/caps.txt"]
    manifest={str(p.relative_to(J)).replace("\\","/"):hashlib.sha256(p.read_bytes()).hexdigest() for p in [*required.values(),*resources]}
    lock=D/"lean-lock.json"
    if not a.write_lock:assert manifest==json.loads(lock.read_bytes())
    start=time.monotonic();report={"lean":version,"modules":{}}
    with tempfile.TemporaryDirectory(prefix="q8-periods-") as t:
        base=Path(t);env=dict(os.environ,LEAN_PATH=t)
        for p in resources:shutil.copyfile(p,base/p.name)
        for n,p in required.items():
            shutil.copyfile(p,base/p.name)
            rec=metric.call([lean,"-j1","-DwarningAsError=true","-o",n+".olean",str((base/p.name).resolve())],base,env)
            assert "sorryAx" not in rec["output"]
            report["modules"][n]=rec
            print(n,rec["wall_s"],rec["output"],flush=True)
    report.update(cpu_s=round(sum(v["cpu_s"] for v in report["modules"].values()),3),wall_s=round(time.monotonic()-start,3),
                  peak_single_bytes=max(v["peak_bytes"] for v in report["modules"].values()))
    if a.write_lock:lock.write_text(json.dumps(manifest,indent=2)+"\n")
    if a.receipt:a.receipt.write_text(json.dumps(report,indent=2)+"\n")
if __name__=="__main__":main()
