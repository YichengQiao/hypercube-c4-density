"""Generate an exact global A chart, or repeat the small-budget solver survey."""
import argparse
from functools import lru_cache
import gzip
import hashlib
import json
import platform
from pathlib import Path
import runpy
import sys
import time
from threading import Timer

from charts import PAIRS

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
base=runpy.run_path(str(J/"phase56/decision-a/model.py"))
@lru_cache(maxsize=1)
def shared():
    edges,_,_=base["cube"](8)
    top,clauses,_,_=base["compact"](8,[88]+[85]*7)
    faces={}
    for k,(a,b) in enumerate(PAIRS):
        i,j=a+1,b+1
        for u in (0,1):
            for v in (0,1):
                row=[n for n,(x,y) in enumerate(edges,1)
                     if ((x^y)&((1<<i)|(1<<j)))==0 and (x>>i)&1==u and (x>>j)&1==v]
                assert len(row)==len(set(row))==192
                faces[k,u,v]=row
    return top,clauses,faces
def predicate(word,dense):
    assert len(word)==8
    if dense:return [(word[7],),tuple(word[:7])]
    return [(-word[7],-x) for x in word[:7]]
def controls():
    for value in range(193):
        f=lambda l:bool(value&(1<<(abs(l)-1)))==(l>0)
        for dense in (False,True):
            assert all(any(map(f,row)) for row in predicate(list(range(1,9)),dense))==((value>=129)==dense)
def model(group,idx):
    top,baseclauses,faces=shared()
    cases=json.loads((HERE/"branches.json").read_bytes())
    m=cases[group][idx]["mask"]
    requirements=[]
    for k in range(21):
        bit=(m>>k)&1
        if group=="seven_faces":
            if bit:requirements.append((k,0,0,True))
        else:
            for u in (0,1):
                for v in (0,1):requirements.append((k,u,v,(u,v)==(bit,1-bit)))
    gates=base["Counter"](top)
    tail=[]
    for k,u,v,yes in requirements:
        tail.extend(predicate(gates.add(faces[k,u,v]),yes))
    return gates.top,baseclauses+gates.clauses+tail
def serialize(n,clauses):
    return (f"p cnf {n} {len(clauses)}\n").encode()+base["body"](clauses)
def survey():
    if sys.platform=="win32":sys.path.insert(0,str(J.parent/"proof/.deps"))
    from pysat.solvers import Glucose4
    import pysat
    groups=json.loads((HERE/"branches.json").read_bytes())
    records=[]
    cpu=time.process_time()
    for g,items in groups.items():
        for i,item in enumerate(items):
            n,cls=model(g,i)
            dat=serialize(n,cls)
            with Glucose4(bootstrap_with=cls) as s:
                s.conf_budget(100)
                timer=Timer(0.30,s.interrupt)
                timer.start()
                try:val=s.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                r=dict(group=g,index=i,mask=item["mask"],variables=n,clauses=len(cls),
                       cnf_sha256=hashlib.sha256(dat).hexdigest(),conflicts=s.accum_stats()["conflicts"],
                       status={None:"UNKNOWN",False:"UNSAT",True:"SAT"}[val])
                if val is False:
                    with Glucose4(bootstrap_with=cls,with_proof=True) as prover:
                        assert prover.solve() is False
                        (HERE/f"{g}-{i}.drat.gz").write_bytes(gzip.compress(("\n".join(prover.get_proof())+"\n").encode(),mtime=0))
                if val is True:
                    es=base["cube"](8)[0];sol=s.get_model()
                    ed=[list(pair) for k,pair in enumerate(es) if sol[k]==k+1]
                    audit=runpy.run_path(str(J.parent/"verification/verify.py"))["audit"](ed,8,683)
                    assert audit["accepted"] and sorted(audit["direction_counts_lsb_first"])==[85]*7+[88]
                    (HERE/f"{g}-{i}.edges.json").write_text(json.dumps(ed))
                records.append(r)
                if (i+1)%16==0 or g=="regular":print(g,i,r["status"],round(time.process_time()-cpu,2),flush=True)
    elapsed=round(time.process_time()-cpu,3)
    (HERE/"probes.json").write_text(json.dumps(dict(solver="Glucose4",python_sat=pysat.__version__,system=platform.system(),conflict_budget=100,wall_timer_seconds_per_search=0.30,cpu_seconds=elapsed,rows=records),indent=2)+"\n")
    from collections import Counter
    print(Counter(r["status"] for r in records),elapsed)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--survey",action="store_true")
    ap.add_argument("--check",action="store_true")
    ap.add_argument("--group",choices=["seven_faces","regular"]);ap.add_argument("--index",type=int)
    ap.add_argument("--output",type=Path)
    a=ap.parse_args();controls()
    if a.survey:survey();return
    if a.check:
        records=json.loads((HERE/"probes.json").read_bytes())["rows"]
        assert [(r["group"],r["index"]) for r in records]==[(g,i) for g,n in [("seven_faces",65),("regular",3)] for i in range(n)]
        for r in records:
            n,clauses=model(r["group"],r["index"])
            assert (n,len(clauses),hashlib.sha256(serialize(n,clauses)).hexdigest())==(r["variables"],r["clauses"],r["cnf_sha256"])
        print("regenerated all",len(records),"physical CNFs");return
    if a.group is None or a.index is None or a.index<0 or a.output is None:ap.error("specify a chart and output")
    a.output.write_bytes(serialize(*model(a.group,a.index)))
if __name__=="__main__":
    main()

