"""Recreate the labelled physical CNF and LRAT from the compressed DRAT in a new directory."""
from argparse import ArgumentParser
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile
import time
from zipfile import ZipFile
from refute import HERE,J,load,model,sha,independent,cpu
from compact import compact

def run(d,ids,output,lean,work_parent=None):
    start=cpu()
    words=load(d)
    archive=HERE/f"d{d}-refutations.zip"
    manifest=json.loads((HERE/f"d{d}-decision.json").read_bytes())
    assert manifest["archive_sha256"]==sha(archive.read_bytes())
    results=[]
    with tempfile.TemporaryDirectory(prefix="shore-lrat-",dir=work_parent) as tmp,ZipFile(archive) as z:
        work=Path(tmp)
        (work/"drat-trim.c").write_bytes(independent.c_checker())
        sp.run(["gcc","-O2","drat-trim.c","-o","checker"],cwd=work,check=True,stdout=sp.DEVNULL,stderr=sp.DEVNULL)
        for i in ids:
            r=manifest["rows"][i]
            _,cnf=model.model(i);drat=gzip.decompress(z.read(f"{i}.gz"))
            assert r["status"]=="UNSAT" and r["switches"]==words[i] and r["cnf"]==sha(cnf) and r["proof_sha256"]==sha(drat)
            (work/"physical.cnf").write_bytes(cnf);(work/"refutation").write_bytes(drat)
            c=sp.run(["./checker","physical.cnf","refutation","-L","trace.lrat"],cwd=work,stdout=sp.PIPE,check=True)
            assert b"s VERIFIED" in c.stdout
            lr=(work/"trace.lrat").read_bytes()
            label=f"D{d}Row{i:04}"
            packed=compact(cnf,lr)
            for nm,data in packed.items():(work/nm).write_bytes(data)
            text=(HERE/"ProofRow.lean").read_text().replace("Shore61.ProofRow","Shore61."+label)
            (work/(label+".lean")).write_text(text)
            if output:
                dest=output/label
                dest.mkdir(exist_ok=True,parents=True)
                for f in [*packed,label+".lean"]:
                    shutil.copyfile(work/f,dest/f)
            receipt={"distance":d,"row":i,"word":words[i],"cnf_sha256":sha(cnf),"lrat_sha256":sha(lr),"bytes_lrat":len(lr)}
            if lean:
                begin=time.monotonic()
                source=str((work/(label+".lean")).resolve())
                if lean.lower().endswith(".exe"):
                    source=sp.check_output(["wslpath","-w",source],text=True).strip()
                p=sp.run([lean,"-j1","-DwarningAsError=true",source],cwd=work,env=dict(os.environ,LEAN_PATH=str(work)),
                    stdout=sp.PIPE,stderr=sp.STDOUT)
                log=p.stdout.decode(errors="replace")
                if p.returncode:raise RuntimeError(log)
                assert "Lean.ofReduceBool" in log and "sorryAx" not in log and label+".full_unsat" in log
                receipt.update(lean_wall_s=round(time.monotonic()-begin,3),axioms=log.strip())
            results.append(receipt)
    print("recreated",len(results),"CPU",round(cpu()-start,3),flush=True)
    return results

if __name__=="__main__":
    a=ArgumentParser();a.add_argument("d",type=int);a.add_argument("row",type=int,nargs="*");a.add_argument("--all",action="store_true");a.add_argument("--receipt",type=Path);a.add_argument("--output",type=Path);a.add_argument("--lean")
    a.add_argument("--work-parent",type=Path)
    args=a.parse_args();ids=range(len(load(args.d))) if args.all else args.row
    if not ids:a.error("select row IDs or --all")
    out=run(args.d,ids,args.output,args.lean,args.work_parent)
    if args.receipt:args.receipt.write_text(json.dumps(out,indent=2)+"\n")

