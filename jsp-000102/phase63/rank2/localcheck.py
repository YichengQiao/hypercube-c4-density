"""Independent full-group, physical-witness and 107-threshold audit, on Linux or WSL."""
from collections import Counter
from hashlib import sha256
from itertools import combinations,permutations
import argparse,json,resource,subprocess,sys,tempfile,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"localproof"))
from encoder107 import build

def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime

def group():
    return [[b^sum((x>>i&1)<<p[i] for i in range(5)) for x in range(32)]
            for p in permutations(range(5)) for b in range(32)]

def orbit(m,group):
    on=[i for i in range(32) if m>>i&1]
    return {sum(1<<p[x] for x in on):p for p in group}

def catalog():
    # A nonzero period splits the cube vertices into 16 pairs. A ten-set uses
    # five pairs. If it had two periods, its size would be divisible by four.
    out={}
    for t in range(1,32):
        pairs=[(1<<x)|(1<<(x^t)) for x in range(32) if x<x^t]
        for pick in combinations(pairs,5):
            m=sum(pick)
            assert m not in out
            out[m]=t.bit_count()
    return out

def physical(h,bot,top):
    edge=[(v,v+2**i) for i in range(5) for v in range(32) if not v&2**i]
    present={(x+32*k,y+32*k) for k,w in enumerate((bot,top)) for j,(x,y) in enumerate(edge) if (w>>j)&1}
    n=len(present)
    assert n>=107 and len(edge)==80 and (bot|top).bit_length()<=80
    present.update((x,x+32) for x in range(32) if not (h>>x)&1)
    count=0
    for x in range(64):
        for y in range(x+1,64):
            d=x^y
            if d.bit_count()!=2 or x&d:continue
            z=d&-d;u=x^z;v=y^z
            assert not {(x,u),(u,y),(x,v),(v,y)}<=present
            count+=1
    assert count==240
    return n

def normalize(m,geo,entry):
    _,h,a,b,c,d,e,f,*_=entry;h=int(h)
    assert h in geo
    layout=[(x+base,(x^1<<k)+base) for base in (0,16) for k in range(4) for x in range(16)
             if not(x>>k&1)]+[(x,x+16) for x in range(16)]
    base=[(x,x+(1<<k)) for k in range(5) for x in range(32) if not x&(1<<k)]
    tr=geo[h]; which={tuple(sorted((tr[x],tr[y]))):i for i,(x,y) in enumerate(base)}
    def convert(a,b,c):
        w=int(a)|int(b)<<32|int(c)<<64
        return sum(1<<which[p] for j,p in enumerate(layout) if w>>j&1)
    bot,top=convert(a,b,c),convert(d,e,f)
    return [bot,top,physical(m,bot,top)]

def direct_cpp(wd,masks):
    exe=wd/"enumerate"
    subprocess.run(["g++","-O3","-std=c++20","-march=native","-Wno-return-type",str(HERE/"localcheck.cpp"),"-o",str(exe)],check=True)
    p=subprocess.run([str(exe)],input="".join(str(m)+"\n" for m in masks),text=True,capture_output=True,check=True)
    items={}
    for line in p.stdout.splitlines():
        *ints,elapsed=line.split()
        m,orbit,pairs,*stops=map(int,ints);assert pairs==105342*orbit
        assert sum(stops[:4])==pairs
        items[m]=[orbit,pairs,*stops]
    assert set(items)==set(masks)
    return items

def main(all_cpp):
    S=HERE.parent
    inputs=[HERE/"local10.json",HERE/"price10-0-12.json",HERE/"price10-12-179.json",S/"global/layers107.cpp",HERE/"localcheck.cpp",S/"localproof/encoder107.py"]
    start=cpu();imgs=group();physical_sets=catalog();size=len(physical_sets)
    base=json.loads(inputs[0].read_bytes());sources=sum((json.loads(f.read_bytes())["rows"] for f in inputs[1:3]),[])
    assert len(base)==len(sources)==179
    stats=Counter();notes=[];to_test=[]
    for i,((typ,m,n),(m0,n0,t,row)) in enumerate(zip(base,sources)):
        geo=orbit(m,imgs)
        assert m==m0 and n==n0==len(geo) and t==107
        for q in geo:assert physical_sets.pop(q)==typ
        event=row[0];stats[event]+=1;stats[event+'_labels']+=n
        item={"id":i,"mask":m,"period_weight":typ,"size":n}
        if event=='YES':item['witness']=normalize(m,geo,row)
        else:
            assert event=="NONE";to_test.append(m)
        notes.append(item)
    assert not physical_sets and len(to_test)==119 and stats['NONE_labels']==91440
    assert size==31*4368
    costs={"geometry_and_witnesses":round(cpu()-start,4)}
    with tempfile.TemporaryDirectory(prefix="q8-period10-") as tmp:
        wd=Path(tmp);proofs={};cpp=[]
        start=cpu()
        if all_cpp:cpp=to_test
        else:
            from pysat.solvers import Glucose4
            import pysat
            assert pysat.__version__=="1.9.dev25"
            source=HERE.parents[2]/"proof/q6_recheck/drat-trim.c"
            inputs.append(source)
            subprocess.run(["gcc","-O2",str(source),"-o",str(wd/"checker")],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
            for m in to_test:
                cl,n,_,_,_=build(m)
                dim=("p cnf %d %d\n"%(n,len(cl))+"".join(" ".join(map(str,r))+" 0\n" for r in cl)).encode()
                with Glucose4(bootstrap_with=cl,with_proof=True) as sol:
                    sol.conf_budget(60000);v=sol.solve_limited()
                    if v is None:cpp.append(m);continue
                    assert v is False
                    proof=("\n".join(sol.get_proof())+"\n").encode();nconf=sol.accum_stats()['conflicts']
                (wd/'physical.cnf').write_bytes(dim);(wd/'proof').write_bytes(proof)
                check=subprocess.run([str(wd/'checker'),'physical.cnf','proof'],cwd=wd,capture_output=True)
                assert check.returncode==0 and b"s VERIFIED" in check.stdout
                proofs[m]=[n,len(cl),sha256(dim).hexdigest(),nconf,sha256(proof).hexdigest()]
        costs['independent_SAT_and_C']=round(cpu()-start,4)
        # The complete two-facet method is also run on the first of every
        # ten negative rows, even if SAT has already certified that mask.
        cpp=sorted(set(cpp)|set(to_test[::10]))
        start=cpu();outside=direct_cpp(wd,cpp);costs['independent_dense_census']=round(cpu()-start,4)
        for x in notes:
            m=x['mask']
            if m in proofs:x['c_verified_drat']=proofs[m]
            if m in outside:x['two_facet']=outside[m]
            if 'witness' not in x:assert m in proofs or m in outside
    return {"inputs":{p.name:sha256(p.read_bytes()).hexdigest() for p in inputs},
        "rows":notes,"counts":dict(stats),"labelled":size,"DRAT_checked":len(proofs),
        "other_method_checked":len(outside),"seconds":costs,
        "peak_KiB":max(resource.getrusage(k).ru_maxrss for k in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))}

if __name__=="__main__":
    pa=argparse.ArgumentParser();pa.add_argument("--all-cpp",action="store_true");pa.add_argument("--record",action="store_true")
    a=pa.parse_args();report=main(a.all_cpp)
    f=HERE/("localcheck-allcpp.json" if a.all_cpp else "localcheck.json")
    if a.record:f.write_text(json.dumps(report,separators=(",",":"))+"\n")
    elif f.exists():
        old=json.loads(f.read_bytes())
        for k in ("inputs","rows","counts","labelled","DRAT_checked","other_method_checked"):assert old[k]==report[k]
    print({k:v for k,v in report.items() if k not in ('rows','inputs')},flush=True)

