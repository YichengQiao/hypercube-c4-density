"""Classify the inclusive P6 <= 6C window with P4 clipped at C."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from resource import RUSAGE_CHILDREN,getrusage
from tempfile import TemporaryDirectory
import argparse,inspect,json,subprocess,sys,time
HERE=Path(__file__).resolve().parent
JSP=HERE.parents[1]
sys.path[:0]=[str(JSP/"phase16/lift"),str(JSP/"phase16/lift_audit")]
import missing
from glue import source,orbit,maps,project
from corners import four_scores,q4restrictions,no_squares

def catalogue():
    rows,C=source(5);fees={};roots=set()
    for price,w in sorted(rows):
        if w in fees:continue
        labels=orbit(5,w);assert not labels&fees.keys()
        roots.add(min(labels));fees.update(dict.fromkeys(labels,price))
    assert len(roots)==91 and len(fees)==137008 and min(fees.values())>0
    return C,roots,fees

def one(mult=6):
    C,roots,fees=catalogue();four=four_scores()
    lines=[f"{len(fees)} {len(four)} {mult}"]
    for w,p in fees.items():lines.append(" ".join(map(str,[int(w in roots),p,*[(w>>(16*i))&65535 for i in range(5)]])))
    lines.extend(f"{w} {v}" for w,v in four.items())
    with TemporaryDirectory() as t:
        exe=Path(t)/"one";subprocess.run(["g++","-O2","-std=c++20","-mbmi2",HERE/"onepair.cpp","-o",exe],check=True)
        raw=subprocess.check_output([exe],input="\n".join(lines)+"\n",text=True,timeout=90).splitlines()
    records={}
    for line in raw[:-1]:
        tag,p,*words=line.split();assert tag=="hit" and len(words)==6
        w=sum(int(v)<<(32*i) for i,v in enumerate(words))
        assert records.setdefault(w,int(p))==int(p)
    tag,*data=raw[-1].split();assert tag=="stats"
    return dict(stats=list(map(int,data)),rows=sorted([s,w] for w,s in records.items()))

def two(mult=6):
    # The inherited brancher chooses two different normals on which both
    # facets are inexpensive. Examine every potential transverse normal and
    # use an exclusive integer sentinel 6C+1 for the inclusive window.
    text=inspect.getsource(missing.compute)
    for old,new in [("k=multiplier-1","k=n-2"),("limit=multiplier*cut","limit=multiplier*cut+1")]:
        assert text.count(old)==1;text=text.replace(old,new)
    ns=dict(missing.compute.__globals__);exec(compile(text,"two-opposite-pairs","exec"),ns)
    res=ns["compute"](mult,6)
    assert res["cutoff"]==mult*80000000000000+1
    return dict(stats={k:v for k,v in res.items() if k!="representatives"},
                rows=res["representatives"],source_sha256=sha256(Path(missing.__file__).read_bytes()).hexdigest())

def summary():
    C,roots,fees=catalogue();four=four_scores();q4=q4restrictions();sub=maps(6)[0]
    all_lab={};classes=[];counts=[]
    for case in ["one","two"]:
        rows=json.loads((HERE/(case+".json")).read_bytes())["checked"]["rows"];counts.append(len(rows))
        for s,w in rows:
            assert no_squares(6,w)
            assert 2*sum(four.get(f(w),C) for i,j,f in q4)==s<=6*C
            low=[project(w,f) in fees for f in sub]
            pairs=sum(low[i] and low[i+1] for i in range(0,12,2))
            assert sum(low)>=7 and (pairs==1 if case=="one" else pairs>=2)
            if w in all_lab:
                assert all_lab[w]==s;continue
            labs=orbit(6,w);assert not labs&all_lab.keys()
            all_lab.update(dict.fromkeys(labs,s))
            classes.append([s,min(labs),len(labs),w.bit_count(),pairs])
    prior=json.loads((JSP/"phase16/lift_audit/corners.json").read_bytes())["canonical"]
    assert sorted(r[:3] for r in classes if r[0]<5*C)==prior
    new=[r for r in classes if r[0]>=5*C]
    return dict(inclusive=6*C,five_root_count=len(roots),five_labels=len(fees),positive_five_min=min(fees.values()),
                rows_by_case=counts,orbits=len(classes),labels=len(all_lab),classes=sorted(classes),
                new_classes=len(new),next_lower=min((r[0] for r in new),default=6*C+2))

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("part",choices=["one","two","summary"]);p.add_argument("--save",action="store_true")
    a=p.parse_args();start=time.process_time();wall=time.perf_counter()
    r=json.loads(json.dumps(dict(one=one,two=two,summary=summary)[a.part]()))
    u=getrusage(RUSAGE_CHILDREN)
    out=dict(checked=r,cpu_s=time.process_time()-start+u.ru_utime+u.ru_stime,wall_s=time.perf_counter()-wall)
    f=HERE/(a.part+".json")
    if a.save:f.write_text(json.dumps(out,indent=1)+"\n")
    else:assert r==json.loads(f.read_bytes())["checked"]
    print({k:v for k,v in r.items() if k not in ("rows","classes")},out["cpu_s"])
