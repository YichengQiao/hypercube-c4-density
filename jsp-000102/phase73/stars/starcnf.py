"""Optional maximum-star constraints for the full phase73 profile A model."""
import argparse,gzip,hashlib,importlib.util,json,resource,time
from pathlib import Path
from itertools import combinations
D=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("base73",D.parent/"decision.py")
A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
def star(sel,legs,top,cs):
    n=len(sel)
    top,rhs=A.counter(top,cs,[-x for x in sel],n)
    clash=[]
    for i,j,x,y in legs:
        top+=1
        cs.extend([[-top,x],[-top,y],[top,-x,-y]])
        clash.append(((1<<i)|(1<<j),top))
    for s in range(1,1<<n):
        # For each independent set, missing incident edges <= n-|s|.
        cs.append([-rhs[n-s.bit_count()]]+[c for m,c in clash if s&m==m])
    return top
def strengthen(n,edges,top,cs):
    tab={tuple(sorted(e)):a+1 for a,e in enumerate(edges)}
    assert len(tab)==n*2**(n-1)
    def v(x,i):return tab[tuple(sorted((x,x^(1<<i))))]
    for x in range(1<<n):
        top=star([v(x,i)for i in range(n)],
                 [(i,j,v(x^(1<<i),j),v(x^(1<<j),i)) for i,j in combinations(range(n),2)],top,cs)
    return top
def control():
    # Exhaust all Q3 graphs. Independent oracle using the square masks and
    # optimal edge counts of graphs agreeing away from each vertex.
    edges=[(x,y) for x,y in combinations(range(8),2)if (x^y).bit_count()==1]
    faces=[[i for i,p in enumerate(edges)if all(((x>>d)&1)==b for x in p)]
           for d in range(3)for b in range(2)]
    assert len(edges)==12 and all(len(s)==4 for s in faces)
    sq=[sum(1<<i for i in s)for s in faces]
    other=[sum(1<<i for i,p in enumerate(edges)if x not in p)for x in range(8)]
    good={m for m in range(4096)if all(m&s!=s for s in sq)}
    best={}
    for m in good:
        for p in other:best[p,m&p]=max(best.get((p,m&p),0),m.bit_count())
    cs=[[-i-1 for i in f]for f in faces]
    strengthen(3,edges,12,cs)
    count=0
    with A.lib.Solver(name="glucose4",bootstrap_with=cs)as s:
        for m in range(4096):
            ok=m in good and all(m.bit_count()==best[p,m&p]for p in other)
            bits=[i+1 if m>>i&1 else -1-i for i in range(12)]
            assert s.solve(assumptions=bits)==ok
            count+=ok
    assert 0<count<len(good)<4096
    return [4096,len(good),count]
def main(args):
    if not __debug__:raise RuntimeError("assertions required")
    t=time.process_time();w=time.monotonic()
    ctrl=control()
    pred,_,cs,edges,cols,fs=next(A.cases())
    assert pred==json.loads((D.parent/"decision.json").read_text())["cases"][0]["formula"]
    top=strengthen(8,edges,pred["variables"],cs)
    raw=A.lib.model.dimacs(top,cs)
    info=dict(parent=pred["sha256"],variables=top,clauses=len(cs),bytes=len(raw),
              sha256=hashlib.sha256(raw).hexdigest(),Q3=ctrl)
    print(info,flush=True)
    if args.emit:args.emit.write_bytes(raw)
    out=D/"starcnf.json"
    if not args.record:
        rec=json.loads(out.read_text())
        assert info==rec["checked"]
        if any(r["result"]=="UNSAT"for r in rec["runs"]):
            A.prev.old.drat(raw,gzip.decompress((D/"proof.drat.gz").read_bytes()))
        if not args.solve:return
    runs=[]
    for name in ["cadical195","glucose4"]:
        b=time.process_time()
        with A.lib.Solver(name=name,bootstrap_with=cs,with_proof=True)as s:
            s.conf_budget(80000);r=s.solve_limited()
            results={True:"SAT",False:"UNSAT",None:"UNKNOWN"}
            row=dict(solver=name,conf_budget=80000,result=results[r],stats=s.accum_stats(),
                     cpu_s=round(time.process_time()-b,3))
            if r is True:
                A.prev.old.D=D;A.prev.old.test_graph(s.get_model(),edges,cols,fs)
            if r is False:
                blob=("\n".join(s.get_proof())+"\n").encode()
                A.prev.old.drat(raw,blob)
                (D/"proof.drat.gz").write_bytes(gzip.compress(blob,mtime=0))
        runs.append(row);print(row,flush=True)
        if r is not None:break
    report=dict(checked=info,runs=runs,cpu_s=round(time.process_time()-t,3),
                wall_s=round(time.monotonic()-w,3),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if args.record:out.write_text(json.dumps(report,indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--emit",type=Path)
    p.add_argument("--record",action="store_true")
    p.add_argument("--solve",action="store_true")
    main(p.parse_args())
