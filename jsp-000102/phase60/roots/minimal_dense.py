"""Emit the all-129 subcase of a regular A chart on the original cube edges."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import time
from threading import Timer

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
P=J/"phase59/global-cases"
sys.path.insert(0,str(P))
spec=importlib.util.spec_from_file_location("dense_parent",P/"model.py")
parent=importlib.util.module_from_spec(spec);spec.loader.exec_module(parent)
def formula(idx):
    root,baseclauses,faces=parent.shared()
    es,_,_=parent.base["cube"](8)
    mask=json.loads((P/"branches.json").read_bytes())["regular"][idx]["mask"]
    gates=parent.base["Counter"](root)
    extra=[]
    for k,(i,j) in enumerate(parent.PAIRS):
        b=(mask>>k)&1
        for u in (0,1):
            for v in (0,1):
                word=gates.add(faces[k,u,v])
                n=129 if (u,v)==(b,1-b) else 128
                extra.extend(parent.base["pins"]([word],[n]))
    for i in range(1,8):
        for v in (0,1):
            inside=[k for k,(x,y) in enumerate(es,1) if ((x>>i)&1)==((y>>i)&1)==v]
            heavy=[k for k in inside if es[k-1][0]^es[k-1][1]==1]
            assert len(inside)==448 and len(heavy)==64
            count=gates.add(inside)
            h=gates.add(heavy)
            choices=[]
            for e,p in [(298,49),(299,44),(300,39)]:
                gates.top+=1; select=gates.top;choices.append(select)
                for bits,target in ((count,e),(h,p)):
                    for t,x in enumerate(bits):
                        extra.append((-select,x if (target>>t)&1 else -x))
            extra.append(tuple(choices))
    return gates.top,baseclauses+gates.clauses+extra
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--chart",choices=[0,1,2],type=int,default=2)
    ap.add_argument("--output",type=Path)
    ap.add_argument("--pilot",action="store_true")
    a=ap.parse_args();start=time.process_time()
    n,cls=formula(a.chart);data=parent.serialize(n,cls)
    report=dict(chart=a.chart,variables=n,clauses=len(cls),dimacs_bytes=len(data),sha256=hashlib.sha256(data).hexdigest())
    old=HERE/f"pilot-{a.chart}.json"
    if old.exists() and not a.pilot:
        expected=json.loads(old.read_bytes())
        assert all(expected[k]==v for k,v in report.items())
    if a.output:a.output.write_bytes(data)
    if a.pilot:
        if sys.platform=="win32":sys.path.insert(0,str(J.parent/"proof/.deps"))
        from pysat.solvers import Glucose4
        with Glucose4(bootstrap_with=cls) as solver:
            timer=Timer(1.0,solver.interrupt);timer.start()
            try:v=solver.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join();solver.clear_interrupt()
            report.update(status={True:"SAT",False:"UNSAT",None:"UNKNOWN"}[v],wall_timer_seconds=1.0,conflicts=solver.accum_stats()["conflicts"])
            if v is False:
                with Glucose4(bootstrap_with=cls,with_proof=True) as prover:
                    assert prover.solve() is False
                    (HERE/f"chart-{a.chart}-129.drat").write_text("\n".join(prover.get_proof())+"\n")
            if v is True:
                es=parent.base["cube"](8)[0];m=solver.get_model()
                (HERE/f"chart-{a.chart}-129.edges.json").write_text(json.dumps([p for i,p in enumerate(es) if m[i]==i+1]))
        report["cpu_seconds"]=round(time.process_time()-start,3)
        (HERE/f"pilot-{a.chart}.json").write_text(json.dumps(report,indent=2)+"\n")
    print(report)
if __name__=="__main__":main()

