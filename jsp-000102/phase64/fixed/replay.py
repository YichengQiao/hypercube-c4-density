"""Cold proof checks with fresh formulas, integer prices and physical 428-edge controls."""
import argparse
from itertools import combinations
from solve import *
from hull import cert as price_check
import probe as upstream_probe
import verify as upstream_verify

def control(i,t):
    _,_,_,m,cuts=rows()[i];axes,ms,_=cuts[0]
    es=list(physical_patterns(t,axes,ms));vs=[vectors(t,h) for h in ms]
    def half(groups):
        cur={(0,0,0,0):[]}
        for g in groups:cur={tuple(x+y for x,y in zip(a,b)):path+[b] for a,path in sorted(cur.items()) for b in sorted(g)}
        return cur
    left,right=half(vs[:4]),half(vs[4:])
    key=next(a for a in sorted(left) if tuple(85-x for x in a) in right)
    choices=left[key]+right[tuple(85-x for x in key)]
    pos=set()
    local_f=[]
    for x in range(16):
        for aa,bb in combinations([1,2,4,8],2):
            if x&(aa|bb):continue
            a=x+aa;b=x+bb;y=a+bb
            local_f.append([LOCAL.index(tuple(sorted(e))) for e in ((x,a),(x,b),(a,y),(b,y))])
    assert len(local_f)==24
    for vec,(ids,tt) in zip(choices,es,strict=True):
        lo,hi=next((a,b) for a,b in tt if tuple((a&s).bit_count()+(b&s).bit_count() for s in BYSIDE)==vec)
        clauses=[[-(v+1+off) for v in sq] for sq in local_f for off in (0,32)]
        for k in range(32):
            a=k+1;b=k+33
            if hi>>k&1:clauses.extend(([a],[b]))
            elif lo>>k&1:clauses.extend(([a,b],[-a,-b]))
            else:clauses.extend(([-a],[-b]))
        with Glucose4(bootstrap_with=clauses) as sol:
            assert sol.solve()
            for v in sol.get_model():
                if v>0:pos.add(1+ids[(v-1)%32]+448*((v-1)//32))
    graph=raw.decode(m,pos);ds,bad=raw.graph_audit(graph)
    counts=[85 if k in axes else 0 for k in range(7)]
    assert ds==counts+[88] and len(graph)==428 and not bad
    bits=[j if j in pos else -j for j in range(1,897)]
    for balanced in (False,True):
        f=formula(i,t,balanced,counts)
        with Glucose4(bootstrap_with=f.rows) as s:assert s.solve(assumptions=bits)
    return {"count":len(graph),"directions":ds,"horizontal_hex":hex(sum(1<<(j-1) for j in pos))}

def main(lean,record):
    initial=cert.cpu();t=first("replay")
    orig=upstream_probe.controls();records={};cold=0
    for f in sorted(d.glob("pilot-*.json")):
        data=json.loads(f.read_bytes())
        for r in data['rows']:
            if r["status"]=="UNSAT":records[r["id"]]=(data.get("balanced",False),r)
    lp=json.loads((d/"lp.json").read_bytes())["rows"]
    checked={}
    with tempfile.TemporaryDirectory(prefix="fixed64cold-") as td:
        wd=Path(td);checker=cert.checker(wd)
        for i in rows():
            g,h,lab,m,cuts=rows()[i]
            entry=dict(global_id=g,quotient=h,label_count_70_spaces=70*lab,control=control(i,t))
            if "certificate" in lp[str(i)]:
                gap=price_check(i,t,lp[str(i)]["certificate"])
                assert gap==lp[str(i)]["gap"]>0
                entry["integer_price_gap"]=gap
            if i in records:
                bal,r=records[i];f=formula(i,t,bal);dim=f.dimacs()
                entry["physical_clauses"]=upstream_verify.projected(m,f)
                assert digest(dim)==r["cnf_sha"]
                path=d/f"mask-{i}{'-balance' if bal else ''}.drat.gz"
                archived=path.read_bytes();pf=gzip.decompress(archived);assert digest(pf)==r["proof_sha"]
                (wd/"formula").write_bytes(dim);(wd/"proof").write_bytes(pf)
                cert.verified(wd);cert.verified(wd,"-L","trace.lrat");lr=(wd/"trace.lrat").read_bytes()
                ent=dict(cnf_sha=digest(dim),drat_sha=digest(pf),gzip_sha=digest(archived),lrat_sha=digest(lr),gzip_bytes=len(archived))
                if lean:
                    for name,v in cert.compact(dim,lr).items():(wd/name).write_bytes(v)
                    name=f"Mask{i:02d}";src=wd/f"{name}.lean"
                    src.write_text((cert.UP/"ProofRow.lean").read_text().replace("Shore61.ProofRow","Fixed64."+name))
                    rr=cert.compiler(lean,src)
                    assert "Fixed64."+name+".full_unsat" in rr["output"] and "sorryAx" not in rr["output"]
                    if lean.endswith(".exe"):cold+=rr['cpu_s']
                    ent["lean"]=rr
                entry["sat"]=ent
            assert "sat" in entry or "integer_price_gap" in entry
            checked[i]=entry
            print("verified",i,flush=True)
    out=dict(checked=checked,stage56_controls=orig,c_source_sha=checker,
        cpu_s=round(cert.cpu()-initial+cold,3),peak_KiB=max([cert.rss()]+[e["sat"]["lean"]["peak_KiB"] for e in checked.values() if "lean" in e.get("sat",{})]))
    path=d/"cold.json"
    if record:path.write_text(json.dumps(out,indent=1)+"\n")
    else:
        prior=json.loads(path.read_bytes())
        if lean:
            for p in (out,prior):
                for c in p['checked'].values():
                    if "sat" in c:c["sat"]["lean"]=c["sat"]["lean"]["output"]
        else:
            for c in prior['checked'].values():
                if "sat" in c:c["sat"].pop("lean",None)
        assert json.loads(json.dumps(out["checked"]))==prior["checked"]
        assert out["stage56_controls"]==prior["stage56_controls"] and out["c_source_sha"]==prior["c_source_sha"]
    print("CPU",out["cpu_s"],"KiB",out["peak_KiB"])
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean");p.add_argument("--record",action="store_true")
    args=p.parse_args();main(args.lean,args.record)


