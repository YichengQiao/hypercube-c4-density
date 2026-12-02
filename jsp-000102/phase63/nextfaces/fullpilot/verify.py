"""Independently compare fixed-edge physical clauses, then replay the C and Lean proofs."""
from hashlib import sha256
from pathlib import Path
import argparse,gzip,json,subprocess,sys,tempfile,time
from model import HERE,ROOT,PHASE,base,build,decode,geometry,graph_audit
sys.path.insert(0,str(PHASE/'shore'))
import run as certificates

def sig(data):return sha256(data).hexdigest()

def projected(m,f):
    # For all 1,792 physical squares, use the opposite diagonal and build the
    # set of remaining signed clauses after all 128 heavy edges are fixed.
    es,_=geometry()
    ix={(x+t*128,y+t*128):1+i+448*t for i,(x,y) in enumerate(es) for t in (0,1)}
    reference=set();total=0
    for x in range(256):
        for y in range(x+1,256):
            d=x^y
            if d.bit_count()!=2 or x&d:continue
            total+=1;u=x^(d&-d);v=y^(d&-d)
            square=[(x,u),(x,v),(u,y),(v,y)]
            if any(y-x==128 and m>>x&1 for x,y in square):continue
            reference.add(tuple(sorted(-ix[q] for q in square if q in ix)))
    assert total==1792
    found={tuple(sorted(row)) for row in f.rows if row and all(-896<=v<0 for v in row) and len(row) in (2,4)}
    assert found==reference
    return len(found)

def case_controls(m):
    from pysat.solvers import Glucose4
    es,_=geometry()
    # Same forty heavy holes as the target. Using only even low vertices on
    # the lower facet gives two selected edges on each lower square.
    positive={i+1 for i,(x,y) in enumerate(es) if x.bit_count()%2==0}
    negative=set()
    for k in range(7):
        direction=[1+448*t+i for t in (0,1) for i,(x,y) in enumerate(es) if x^y==1<<k]
        negative.update(direction[:85])
    returned={}
    for tag,bits,valid in (("same_holes_positive",positive,True),("exact_A_negative",negative,False)):
        graph=decode(m,bits);degrees,cycles=graph_audit(graph)
        assert degrees[-1]==88 and (not cycles)==valid
        if not valid:assert degrees==[85]*7+[88]
        f,_=build(m,degrees[:7],0)
        with Glucose4(bootstrap_with=f.rows) as s:
            assert s.solve(assumptions=[i if i in bits else -i for i in range(1,897)])==valid
        returned[tag]=[len(graph),degrees,len(cycles)]
    return returned

def main(lean,record,resume=False):
    reports=sorted(HERE.glob("pilot-*.json"));assert reports
    closed={};allrows={}
    for path in reports:
        r=json.loads(path.read_bytes())
        for row in r["rows"]:
            i=row["id"]
            assert row["sha256"]==allrows.setdefault(i,row)["sha256"]
            if row["status"]=="UNSAT":closed[i]=row
    ver={}
    for i,row in sorted(allrows.items()):
        g,h,orbit,m=base()[i]
        assert (g,h,orbit,hex(m))==(row["global_open_id"],row["quotient_mask"],row["orbit_per_period_space"],row["heavy_holes_hex"])
        f,summary=build(m)
        assert sig(f.dimacs())==row["sha256"]
        ver[i]={"dimacs":row["sha256"],"projected_squares":projected(m,f),"controls":case_controls(m)}
    path=HERE/'verified.json'
    old=json.loads(path.read_bytes()) if resume and record else {}
    t=certificates.cpu();native=0
    with tempfile.TemporaryDirectory(prefix="q8-fullpilot-") as td:
        wd=Path(td);checker=certificates.checker(wd)
        for i,row in sorted(closed.items()):
            f,_=build(base()[i][-1]);dim=f.dimacs();(wd/"formula").write_bytes(dim)
            archived=(HERE/f"proof-{i}.drat.gz").read_bytes();proof=gzip.decompress(archived)
            if str(i) in old.get("rows",{}) and "lrat_sha256" in old["rows"][str(i)]:
                prior=old["rows"][str(i)]
                assert prior["dimacs"]==sig(dim) and prior["archive_sha256"]==sig(archived) and prior["proof_sha256"]==sig(proof)
                assert prior["controls"]==ver[i]["controls"] and prior["projected_squares"]==ver[i]["projected_squares"]
                ver[i]=prior;continue
            (wd/"proof").write_bytes(proof)
            certificates.verified(wd)
            certificates.verified(wd,"-L","trace.lrat")
            lr=(wd/"trace.lrat").read_bytes()
            data=certificates.compact(dim,lr)
            for fn,v in data.items():(wd/fn).write_bytes(v)
            name=f"Mask{i:02d}"
            src=wd/f"{name}.lean"
            src.write_text((certificates.UP/"ProofRow.lean").read_text().replace("Shore61.ProofRow","FullPilot63."+name))
            lm=certificates.compiler(lean,src)
            assert "'FullPilot63."+name+".full_unsat'" in lm['output'] and 'sorryAx' not in lm['output']
            if lean.lower().endswith('.exe'):native+=lm['cpu_s']
            ver[i].update(archive_sha256=sig(archived),archive_bytes=len(archived),proof_sha256=sig(proof),lrat_sha256=sig(lr),
                output=lm['output'],lean_s=lm['cpu_s'],peak_KiB=lm['peak_KiB'])
            print("C/Lean checked",i,lm['cpu_s'],lm['peak_KiB'],flush=True)
    obj={"closed":sorted(closed),"tested":sorted(allrows),"unclosed":sorted(set(allrows)-set(closed)),
        "checker_sha256":checker,"rows":ver,"cpu_verify":round(old.get("cpu_verify",0)+certificates.cpu()-t+native,5),
        "version":subprocess.check_output([lean,"--version"],text=True).strip()}
    obj=json.loads(json.dumps(obj))
    if record:path.write_text(json.dumps(obj,indent=1)+"\n")
    else:
        old=json.loads(path.read_bytes())
        strip=lambda o:{i:{k:v for k,v in rec.items() if k not in ("lean_s","peak_KiB")} for i,rec in o["rows"].items()}
        assert strip(old)==strip(obj) and old["closed"]==obj["closed"] and old["checker_sha256"]==checker
    print("closed",obj["closed"],"cpu",obj["cpu_verify"])

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean",required=True);p.add_argument("--record",action="store_true")
    p.add_argument("--resume",action="store_true",help="For recording only: keep hash-validated prior C and Lean receipts.")
    a=p.parse_args();main(a.lean,a.record,a.resume)

