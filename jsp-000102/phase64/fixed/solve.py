"""A fixed mask formula with the complete optimal occupancies on eight four-cells."""
from tables import *
import argparse,gzip,time,resource
from pysat.solvers import Glucose4
sys.path.insert(0,str(up.parent/"shore"))
import run as cert
def formula(i,t,balanced=False,counts=(85,)*7):
    _,_,_,m,cuts=rows()[i];f,meta=raw.build(m,counts,cut=-1)
    axes,masks,caps=cuts[0]
    if balanced:
        from balance import add_balance
        add_balance(f,list(physical_patterns(t,axes,masks)))
        return f
    # x,y are physical edges; encode a binary pair of literals describing slot multiplicity.
    for ids,table in physical_patterns(t,axes,masks):
        # A deterministic acyclic word recognizer in geometric edge order.
        # State true and physical multiplicity j force the listed child for j.
        # A terminal 0 rejects; 1 accepts.
        states={}
        def node(k,words):
            if not words:return 0
            if k==32:return 1
            bins=[[],[],[]]
            for a,b in words:bins[((a>>k)&1)+((b>>k)&1)].append((a,b))
            targets=tuple(node(k+1,g) for g in bins)
            if len(set(targets))==1:return targets[0]
            key=(k,targets)
            if key in states:return states[key]
            f.n+=1;q=f.n;states[key]=q
            x=1+ids[k];y=x+448
            blockers=(([x,y],),([-x,y],[x,-y]),([-x,-y],))
            for c,groups in zip(targets,blockers):
                if c==1:continue
                for bs in groups:f.rows.append([-q]+bs+([c] if c else []))
            return q
        head=node(0,table);assert head>1;f.rows.append([head])
    return f
def first(mode,skip=False):
    with tempfile.TemporaryDirectory(prefix="fixed64-") as ds:
        wd=Path(ds)
        sp.run(["g++","-O3","-std=c++20","-march=native",str(d/"patterns.cpp"),"-o",str(wd/"patterns")],capture_output=True,check=True)
        return generate(wd/"patterns")
def run(ids,budget,record,balanced):
    start=cert.cpu();t=first("discover");records=[]
    with tempfile.TemporaryDirectory(prefix="fixed64-") as td:
        wd=Path(td);cert.checker(wd)
        for i in ids:
            st=cert.cpu();f=formula(i,t,balanced);dim=f.dimacs()
            with Glucose4(bootstrap_with=f.rows,with_proof=True) as s:
                s.conf_budget(budget);flag=s.solve_limited();stats=s.accum_stats()
                r=dict(id=i,status={None:"UNKNOWN",True:"SAT",False:"UNSAT"}[flag],conflicts=stats["conflicts"],
                    cnf_sha=digest(dim),bytes=len(dim),variables=f.n,clauses=len(f.rows))
                if flag:
                    edges=raw.decode(rows()[i][3],{x for x in s.get_model() if x>0})
                    ds,bad=raw.graph_audit(edges);assert ds==[85]*7+[88] and not bad
                    (d/f"witness-{i}.json").write_text(json.dumps({"edges":sorted(edges)})+"\n")
                if flag is False:
                    (wd/"formula").write_bytes(dim);(wd/"proof").write_text("\n".join(s.get_proof())+"\n")
                    cert.verified(wd,"-l","trim","-C")
                    proof=(wd/"trim").read_bytes();p=d/f"mask-{i}{'-balance' if balanced else ''}.drat.gz"
                    if record:p.write_bytes(gzip.compress(proof,compresslevel=7,mtime=0))
                    else:assert gzip.decompress(p.read_bytes())==proof
                    r.update(proof_sha=digest(proof),compressed=p.stat().st_size)
            r["cpu_s"]=round(cert.cpu()-st,4);records.append(r);print(i,r["status"],r["conflicts"],r["cpu_s"],flush=True)
    rep=dict(rows=records,balanced=balanced,requested_conflicts=budget,cpu_s=round(cert.cpu()-start,4),peak_KiB=cert.rss())
    name=d/("pilot-"+str(budget)+("-balance-" if balanced else "-")+"-".join(map(str,ids))+".json")
    if record:name.write_text(json.dumps(rep,indent=1)+"\n")
    else:
        old=json.loads(name.read_bytes());remove=lambda rs:[{k:v for k,v in r.items() if k!="cpu_s"} for r in rs]
        assert remove(records)==remove(old["rows"])
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--ids",type=int,nargs="+",required=True)
    p.add_argument("--budget",type=int,required=True);p.add_argument("--record",action="store_true")
    p.add_argument("--balance",action="store_true");a=p.parse_args();run(a.ids,a.budget,a.record,a.balance)


