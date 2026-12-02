"""Build the full physical theorem and its locally reconstructed proof in isolation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
SOURCES=("LocalCaps63.lean","Mask107.lean","MaskBridge63.lean")
DATA=("vars.txt","rules.txt","full.txt","core.txt","core.ids","dense.lrat")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def compile_all(lean,data):
    # When Windows Lean is called via WSL, stage on the Windows filesystem.
    with tempfile.TemporaryDirectory(prefix="q8-mask107-compile-") as t:
        wd=Path(t)
        for name in (*SOURCES,*DATA):shutil.copyfile(data/name,wd/name)
        info={}
        for name in SOURCES:
            f=wd/name
            before=time.perf_counter()
            p=subprocess.Popen([lean,"-j1","-DwarningAsError=true","-o",str(f.with_suffix(".olean")),str(f)],
                cwd=wd,env={**os.environ,"LEAN_PATH":str(wd)},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            out=p.communicate()[0].decode("utf-8",errors="replace")
            if p.returncode:raise RuntimeError(out)
            if name=="MaskBridge63.lean":
                assert all(k in out for k in ["MaskBridge63.graphToFormula","MaskBridge63.max106","MaskBridge63.sharp106","Lean.ofReduceBool"])
                assert "sorryAx" not in out
            row={"wall_s":round(time.perf_counter()-before,4),"output":out.strip(),"sha256":sha(f)}
            if os.name=="nt":
                import ctypes
                from ctypes import wintypes
                times=[ctypes.c_uint64() for _ in range(4)]
                assert ctypes.windll.kernel32.GetProcessTimes(wintypes.HANDLE(int(p._handle)),*(ctypes.byref(z) for z in times))
                row["cpu_s"]=(times[2].value+times[3].value)/1e7
            info[name]=row
            shutil.copyfile(f.with_suffix(".olean"),data/f.with_suffix(".olean").name)
        return {"modules":info,"data":{k:sha(wd/k) for k in DATA},
                "lean":subprocess.check_output([lean,"--version"],text=True).strip()}


def main():
    pa=argparse.ArgumentParser()
    pa.add_argument("--lean",required=True)
    pa.add_argument("--export",type=Path)
    pa.add_argument("--compile-files",type=Path)
    pa.add_argument("--record",action="store_true")
    a=pa.parse_args()
    if a.compile_files:
        print(json.dumps(compile_all(a.lean,a.compile_files)));return
    with tempfile.TemporaryDirectory(prefix="q8-mask107-replay-") as tmp:
        out=a.export.resolve() if a.export else Path(tmp)
        subprocess.run([sys.executable,"-B",str(HERE/"refute107.py"),"--lean",a.lean,"--export",str(out)],check=True)
        if os.name!="nt" and a.lean.lower().endswith(".exe"):
            windows=lambda q:subprocess.check_output(["wslpath","-w",str(q)],text=True).strip()
            cp=subprocess.check_output(["python.exe",windows(Path(__file__).resolve()),"--lean",windows(a.lean),
                    "--compile-files",windows(out)],text=True)
            result=json.loads(cp)
        else:result=compile_all(a.lean,out)
        receipt=HERE/"bridge107.json"
        if a.record:receipt.write_text(json.dumps(result,indent=2)+"\n")
        else:
            old=json.loads(receipt.read_bytes())
            assert old["data"]==result["data"]
            assert all([old["modules"][n][k] for k in ("output","sha256")]==[result["modules"][n][k] for k in ("output","sha256")] for n in SOURCES)
        print(result["modules"]["MaskBridge63.lean"]["output"])

if __name__=="__main__":main()

