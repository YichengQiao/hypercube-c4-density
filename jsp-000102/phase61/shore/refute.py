"""Discover and independently replay the full physical CNFs for a fixed distance triple."""
import argparse
from collections import Counter
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import resource
import subprocess as sp
import sys
import tempfile
import time
from zipfile import ZipFile,ZIP_STORED

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
def module(name,source):
    spec=importlib.util.spec_from_file_location(name,source)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
model=module("triad_model",J/"phase59/triads/decide.py")
independent=module("physical_audit",J/"phase59/triads/audit.py")
def sha(data):return hashlib.sha256(data).hexdigest()
def load(d):
    raw=gzip.decompress((HERE/f"d{d}.txt.gz").read_bytes())
    meta=json.loads((HERE/f"d{d}.json").read_bytes())
    assert sha(raw)==meta["sha256"]
    model.WORDS=[list(map(int,r.split())) for r in raw.splitlines()]
    model.physical.readrow=lambda i:model.WORDS[i]
    return model.WORDS
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+u.ru_stime+u.ru_utime
def go(d,discover,limit,pilot):
    start=cpu();wall=time.monotonic();words=load(d)
    stem=f"d{d}"+("-pilot" if pilot else "")
    arc=HERE/(stem+"-refutations.zip");mp=HERE/(stem+"-decision.json")
    if not discover:
        prior=json.loads(mp.read_bytes())
        assert prior["archive_sha256"]==sha(arc.read_bytes())
    else:from pysat.solvers import Glucose4
    independent_checker=independent.direct_checker()
    faces,stars=independent_checker["geometry"]()
    records=[]
    with tempfile.TemporaryDirectory() as name:
        temp=Path(name)
        (temp/"drat-trim.c").write_bytes(independent.c_checker())
        sp.run(["gcc","-O2","drat-trim.c","-o","checker"],cwd=temp,check=True,stdout=sp.DEVNULL,stderr=sp.DEVNULL)
        with ZipFile(arc,"w" if discover else "r",compression=ZIP_STORED) as z:
            for i,w in enumerate(words[:3] if pilot else words):
                c,b=model.model(i)
                if discover:
                    r=dict(row=i,switches=w,cnf=sha(b),variables=c.n,clauses=len(c.cl))
                else:
                    r=prior["rows"][i]
                    assert (r["row"],r["switches"],r["cnf"],r["variables"],r["clauses"])==(i,w,sha(b),c.n,len(c.cl))
                # Compute the four-edge clauses anew from cube diagonals.
                _,geom=model.physical.make(i,None,spins=False,roots_mode="empties")
                word=set(w);used={abs(l)-1 for clause in c.cl for l in clause if abs(l)<c.one}
                extra=sum(used.issuperset(f) and not word.intersection(f) for f in model.physical.faces)
                independent_checker["clauses"](c,w,faces,stars,dict(base_geometry=geom,added_odd_faces=extra))
                (temp/"f.cnf").write_bytes(b)
                if discover:
                    with Glucose4(bootstrap_with=c.cl,with_proof=True) as solver:
                        solver.conf_budget(limit);v=solver.solve_limited()
                        r.update(status={False:"UNSAT",None:"UNKNOWN",True:"LOCAL_SAT"}[v],conflicts=solver.accum_stats()["conflicts"])
                        if v is False:
                            p=("\n".join(solver.get_proof())+"\n").encode()
                            (temp/"raw").write_bytes(p)
                            cmd=sp.run(["./checker","f.cnf","raw","-l","trim","-C"],cwd=temp,check=True,stdout=sp.PIPE)
                            assert b"s VERIFIED" in cmd.stdout
                            proof=(temp/"trim").read_bytes();r.update(proof_sha256=sha(proof),raw_proof_bytes=len(p))
                            z.writestr(f"{i}.gz",gzip.compress(proof,compresslevel=6,mtime=0))
                        if v is True:r["positive"]=[x for x in solver.get_model() if x>0]
                if r["status"]=="UNSAT":
                    p=gzip.decompress(z.read(f"{i}.gz"))
                    assert sha(p)==r["proof_sha256"]
                    (temp/"proof").write_bytes(p)
                    ck=sp.run(["./checker","f.cnf","proof"],cwd=temp,stdout=sp.PIPE,check=True)
                    assert b"s VERIFIED" in ck.stdout
                if r["status"]=="LOCAL_SAT":
                    truth=set(r["positive"]);assert all(any((abs(l) in truth)==(l>0) for l in cl) for cl in c.cl)
                records.append(r)
                if (i+1)%40==0:print(d,i+1,dict(Counter(r["status"] for r in records)),round(cpu()-start,3),flush=True)
            assert set(z.namelist())=={f"{r['row']}.gz" for r in records if r["status"]=="UNSAT"}
    metrics=dict(cpu_s=round(cpu()-start,3),wall_s=round(time.monotonic()-wall,3),
        peak_KiB=max(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),bytes=arc.stat().st_size)
    if discover:mp.write_text(json.dumps(dict(rows=records,archive_sha256=sha(arc.read_bytes()),metrics=metrics),separators=(",",":"))+"\n")
    print("distance",d,dict(Counter(r["status"] for r in records)),metrics,flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("d",type=int);p.add_argument("--discover",action="store_true");p.add_argument("--pilot",action="store_true");p.add_argument("--conflicts",type=int,default=30000)
    a=p.parse_args();go(a.d,a.discover,a.conflicts,a.pilot)

