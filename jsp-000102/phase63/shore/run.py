"""Shard the d=3 physical necessary formulas and replay their complete-CNF Lean proofs."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess as sp
import sys
import tempfile
import time
from zipfile import ZipFile,ZipInfo,ZIP_STORED

HERE=Path(__file__).resolve().parent
UP=HERE.parents[1]/"phase61/shore"
sys.path.insert(0,str(UP))
import refute as parent
from compact import compact

def sha(b):return hashlib.sha256(b).hexdigest()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_stime+r.ru_utime
def rss():
    return max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
def write(path,obj):
    tmp=path.with_suffix(path.suffix+".tmp")
    tmp.write_text(json.dumps(obj,separators=(",",":"),sort_keys=True)+"\n");tmp.replace(path)

def inputs():
    words=parent.load(3)
    ledger=json.loads((UP/"coverage.json").read_bytes())["3"]["routes"]
    assert len(words)==len(ledger)==484
    assert Counter(r[0] for r in ledger)=={"new":470,"older_split":14}
    assert [r[1] for r in ledger if r[0]=="new"]==list(range(509,979))
    return words,ledger

# The first three rows are a separately sealed pilot; subsequent chunks hold at most 24 entries.
GROUPS=[(0,3)]+[(a,min(a+24,484)) for a in range(3,484,24)]

def check_geometry(c,i,w,geo,faces,stars):
    _,base=parent.model.physical.make(i,None,spins=False,roots_mode="empties")
    used={abs(l)-1 for cl in c.cl for l in cl if abs(l)<c.one}
    word=set(w)
    extra=sum(used.issuperset(f) and not word.intersection(f) for f in parent.model.physical.faces)
    geo["clauses"](c,w,faces,stars,dict(base_geometry=base,added_odd_faces=extra))

def checker(work):
    src=parent.independent.c_checker()
    (work/"check.c").write_bytes(src)
    sp.run(["gcc","-O2","check.c","-o","check"],cwd=work,check=True,stdout=sp.DEVNULL,stderr=sp.DEVNULL)
    return sha(src)

def verified(work,*options):
    p=sp.run(["./check","formula","proof",*options],cwd=work,capture_output=True)
    if p.returncode or b"s VERIFIED" not in p.stdout:
        raise RuntimeError(p.stdout[-1500:]+p.stderr[-1500:])

def pathwin(p):return sp.check_output(["wslpath","-w",str(p)],text=True).strip()
def compiler(lean,source):
    start=time.monotonic()
    if lean.lower().endswith(".exe"):
        if not shutil.which("python.exe"):raise RuntimeError("metered WSL/Windows replay requires python.exe on PATH")
        raw=sp.check_output(["python.exe",pathwin(HERE/"winlean.py"),pathwin(lean),pathwin(source)],text=True)
        return json.loads(raw)
    old=cpu()
    p=sp.run([lean,"-j1","-DwarningAsError=true",str(source)],cwd=source.parent,capture_output=True,
        env={**os.environ,"LEAN_PATH":str(source.parent)})
    if p.returncode:raise RuntimeError(p.stdout+p.stderr)
    return dict(output=p.stdout.decode().strip(),cpu_s=cpu()-old,wall_s=time.monotonic()-start,peak_KiB=rss())

def batch(args):
    a,b=GROUPS[args.group]
    prefix=HERE/f"part-{a:03d}-{b-1:03d}"
    arc=prefix.with_suffix(".zip");manifest=prefix.with_suffix(".json")
    leanrec=HERE/(prefix.name+"-lean.json")
    if args.mode=="discover" and (manifest.exists() or arc.exists()):raise FileExistsError(manifest)
    if args.mode=="lean" and not args.lean:raise ValueError("--lean required")
    words,ledger=inputs()
    if args.mode!="discover":
        saved=json.loads(manifest.read_bytes())
        assert sha(arc.read_bytes())==saved["archive_sha256"]
    geo=parent.independent.direct_checker();faces,stars=geo["geometry"]()
    rows=[];start=cpu();clock=time.monotonic();wc=0.
    path=arc.with_suffix(".partial") if args.mode=="discover" else arc
    with tempfile.TemporaryDirectory(prefix="shore63-",dir=args.work_parent) as tmp:
        work=Path(tmp);ch=checker(work)
        if args.mode=="lean":
            ver=sp.check_output([args.lean,"--version"],text=True).strip()
            assert "version 4.19.0" in ver
        with ZipFile(path,"w" if args.mode=="discover" else "r",compression=ZIP_STORED) as z:
            for i in range(a,b):
                w=words[i];c,bin_=parent.model.model(i)
                check_geometry(c,i,w,geo,faces,stars)
                meta=dict(row=i,word=w,route=ledger[i],cnf_sha256=sha(bin_),variables=c.n,clauses=len(c.cl))
                (work/"formula").write_bytes(bin_)
                file=f"{i}.drat.gz"
                if args.mode=="discover":
                    from pysat.solvers import Glucose4
                    with Glucose4(bootstrap_with=c.cl,with_proof=True) as solver:
                        solver.conf_budget(args.conflicts)
                        ans=solver.solve_limited()
                        meta.update(conflicts=solver.accum_stats()["conflicts"],status={True:"LOCAL_SAT",False:"UNSAT",None:"UNKNOWN"}[ans])
                        if ans is True:meta["positive"]=[x for x in solver.get_model() if x>0]
                        if ans is False:
                            raw=("\n".join(solver.get_proof())+"\n").encode()
                            (work/"proof").write_bytes(raw)
                            verified(work,"-l","trim","-C")
                            drat=(work/"trim").read_bytes()
                            meta.update(raw_bytes=len(raw),proof_bytes=len(drat),proof_sha256=sha(drat))
                            z.writestr(ZipInfo(file,date_time=(2026,1,1,0,0,0)),gzip.compress(drat,compresslevel=6,mtime=0))
                else:
                    old=saved["rows"][i-a]
                    assert all(old[k]==v for k,v in meta.items())
                    meta=old.copy()
                if meta["status"]=="UNSAT":
                    drat=gzip.decompress(z.read(file))
                    assert sha(drat)==meta["proof_sha256"]
                    (work/"proof").write_bytes(drat)
                    if args.mode!="lean":verified(work)
                    else:
                        verified(work,"-L","trace.lrat")
                        lr=(work/"trace.lrat").read_bytes()
                        files=compact(bin_,lr)
                        for key,data in files.items():(work/key).write_bytes(data)
                        name=f"D3Row{i:04d}"
                        src=work/(name+".lean")
                        src.write_text((UP/"ProofRow.lean").read_text().replace("Shore61.ProofRow","Shore63."+name))
                        lm=compiler(args.lean,src)
                        assert name+".full_unsat" in lm["output"] and "Lean.ofReduceBool" in lm["output"] and "sorryAx" not in lm["output"]
                        if args.lean.lower().endswith(".exe"):wc+=lm["cpu_s"]
                        meta=dict(row=i,cnf_sha256=meta["cnf_sha256"],drat_sha256=meta["proof_sha256"],
                            lrat_sha256=sha(lr),lrat_bytes=len(lr),packed={k:sha(v) for k,v in files.items()},
                            **lm)
                elif meta["status"]=="LOCAL_SAT":
                    tr=set(meta["positive"])
                    assert all(any((abs(l) in tr)==(l>0) for l in cl) for cl in c.cl)
                rows.append(meta)
            statuses={r["row"] for r in (rows if args.mode=="discover" else saved["rows"]) if r["status"]=="UNSAT"}
            assert set(z.namelist())=={f"{i}.drat.gz" for i in statuses}
    metrics=dict(cpu_s=round(cpu()-start+wc,4),wall_s=round(time.monotonic()-clock,4),
                 peak_KiB=max([rss()]+[r.get("peak_KiB",0) for r in rows]))
    if args.mode=="discover":
        if path.stat().st_size>=8_000_000:raise ValueError("archive would exceed the release cap")
        path.replace(arc)
        write(manifest,dict(rows=rows,checker_sha256=ch,requested_conflicts=args.conflicts,
                            archive_sha256=sha(arc.read_bytes()),bytes=arc.stat().st_size,metrics=metrics))
    else:assert ch==saved["checker_sha256"]
    if args.mode=="lean":
        if args.record:write(leanrec,dict(rows=rows,metrics=metrics,version=ver))
        else:
            prior=json.loads(leanrec.read_bytes())
            clean=lambda r:{k:v for k,v in r.items() if k not in ("cpu_s","wall_s","peak_KiB")}
            assert [clean(r) for r in rows]==[clean(r) for r in prior["rows"]]
    if args.mode=="check" and args.record:write(HERE/(prefix.name+"-cold.json"),dict(metrics=metrics,rows=[r["row"] for r in rows],archive_sha256=saved["archive_sha256"]))
    print(args.mode,a,b,len(rows),metrics,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("mode",choices=("discover","check","lean"))
    p.add_argument("group",type=int,choices=range(len(GROUPS)))
    p.add_argument("--conflicts",type=int,default=30000)
    p.add_argument("--lean");p.add_argument("--record",action="store_true")
    p.add_argument("--work-parent",type=Path)
    batch(p.parse_args())

