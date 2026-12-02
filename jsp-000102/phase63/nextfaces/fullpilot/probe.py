"""Run fixed representative/budget probes; a satisfiable result is a physical edge list."""
from collections import Counter
from hashlib import sha256
import argparse,gzip,importlib.util,json,resource,subprocess,sys,tempfile,time
from pathlib import Path
from pysat.solvers import Glucose4
from model import HERE,ROOT,base,build,decode,geometry,graph_audit


def old_module():
    s=importlib.util.spec_from_file_location("portable_A",ROOT/"jsp-000102/phase56/decision-a/model.py")
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m


def controls():
    old=old_module();source=ROOT/"verification/q8_odd_square_682.json"
    raw=source.read_bytes()
    assert sha256(raw).hexdigest()=="edb710f7fb007d703cf6154966ffd2b615907097433945ebfa8701fa1239e70d"
    seed={tuple(e) for e in json.loads(raw)["edges"]};counts,bad=graph_audit(seed)
    assert len(seed)==682 and not bad
    # The fixed heavy direction is geometric coordinate 7. On this witness
    # it also has 88 edges, so there are the required forty holes.
    m=sum(1<<x for x in range(128) if (x,x+128) not in seed)
    assert m.bit_count()==40
    es,_=geometry()
    oldes,_,_=old.cube(8)
    result={}
    for name,edges,expected in (("positive682",seed,True),("negative683",seed|{(0,8)},False)):
        d,b=graph_audit(edges)
        pos={1+i+448*t for i,(x,y) in enumerate(es) for t in (0,1) if (x+128*t,y+128*t) in edges}
        assert decode(m,pos)==edges
        bits=[i if i in pos else -i for i in range(1,897)]
        f,_=build(m,d[:7],cut=0)
        _,oldrows,_,_=old.compact(8,d)
        oldbits=[i+1 if e in edges else -i-1 for i,e in enumerate(oldes)]
        for rows,assumptions in ((f.rows,bits),(oldrows,oldbits)):
            with Glucose4(bootstrap_with=rows) as sol:
                assert sol.solve(assumptions=assumptions)==expected
        result[name]={"counts":d,"full_squares":len(b),"accepted":expected}
    top,oldrows,_,_=old.compact(8,old.PROFILE)
    digest=sha256(old.dimacs(top,oldrows)).hexdigest()
    assert digest==json.loads((ROOT/"jsp-000102/phase56/decision-a/models.json").read_bytes())["compact_sha256"]
    result["original_A_hash"]=digest
    return result


def main(record,budget,ids,cut):
    controls_result=controls()
    full=base();out=[];start=time.process_time()
    for i in ids:
        t=time.process_time();j,seed,weight,m=full[i]
        f,meta=build(m,cut=cut);dim=f.dimacs()
        with Glucose4(bootstrap_with=f.rows) as sol:
            sol.conf_budget(budget);flag=sol.solve_limited();stats=sol.accum_stats()
            if flag:
                actual=decode(m,{v for v in sol.get_model() if v>0});direction,b=graph_audit(actual)
                assert len(actual)==683 and direction==[85]*7+[88] and not b
                witness=HERE/f"witness-{i}.json";witness.write_text(json.dumps({"edges":sorted(actual)})+"\n")
            elif flag is False:
                with Glucose4(bootstrap_with=f.rows,with_proof=True) as prover:
                    assert prover.solve() is False
                    raw=("\n".join(prover.get_proof())+"\n").encode()
                with tempfile.TemporaryDirectory() as td:
                    wd=Path(td);(wd/"f").write_bytes(dim);(wd/"p").write_bytes(raw)
                    subprocess.run(["gcc","-O2",str(ROOT/"proof/q6_recheck/drat-trim.c"),"-o",str(wd/"verify")],check=True,capture_output=True)
                    check=subprocess.run([str(wd/"verify"),"f","p","-l","trim","-C"],cwd=wd,capture_output=True)
                    assert check.returncode==0 and b"s VERIFIED" in check.stdout
                    proof=gzip.compress((wd/"trim").read_bytes(),mtime=0)
                outfile=HERE/f"proof-{i}.drat.gz"
                if record:outfile.write_bytes(proof)
                else:assert gzip.decompress(outfile.read_bytes())==gzip.decompress(proof)
        out.append({"id":i,"global_open_id":j,"quotient_mask":seed,"heavy_holes_hex":hex(m),"orbit_per_period_space":weight,
              "requested_conflicts":budget,"status":{None:"UNKNOWN",False:"UNSAT",True:"SAT"}[flag],
              "sha256":sha256(dim).hexdigest(),"bytes":len(dim),"model":meta,"stats":stats,"cpu_s":round(time.process_time()-t,4)})
        print(i,out[-1]["status"],stats["conflicts"],out[-1]["cpu_s"],flush=True)
    ru=resource.getrusage(resource.RUSAGE_CHILDREN)
    result={"controls":controls_result,"rows":out,"total_row_cpu":round(time.process_time()-start+ru.ru_utime+ru.ru_stime,4),
            "peak_process_KiB":max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,ru.ru_maxrss)}
    outpath=HERE/f"pilot-{ids[0]}-{len(ids)}-{budget}-cut{cut}.json"
    if record:outpath.write_text(json.dumps(result,separators=(",",":"))+"\n")
    else:
        previous=json.loads(outpath.read_bytes());assert previous["controls"]==controls_result
        def det(r):return {k:v for k,v in r.items() if k!="cpu_s"}
        assert all(det(v)==det(k) for k,v in zip(out,previous['rows'],strict=True))
    return result

if __name__=="__main__":
    pa=argparse.ArgumentParser();pa.add_argument("--record",action="store_true")
    pa.add_argument("--budget",type=int,default=5000)
    pa.add_argument("--ids",nargs="+",type=int,default=[3,27,23,26,37]);pa.add_argument("--cut",type=int,default=0)
    args=pa.parse_args();main(args.record,args.budget,args.ids,args.cut)

