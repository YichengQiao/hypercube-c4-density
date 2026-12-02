"""Fix one actual 299-edge seven-facet; allow all 448 opposite edges and all 128 crossing positions."""
from pathlib import Path
from itertools import combinations
import hashlib,json,os,sys,time,threading
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
if os.name=="nt":
    sys.path.insert(0,str(J.parent/"proof/.deps"))
sys.path.insert(0,str(J/"phase56/decision-a"))
sys.path.insert(0,str(J.parent/"verification"))
from model import cube,Counter,pins,dimacs
from verify import audit
from pysat.solvers import Glucose4

seed={tuple(map(int,l.split())) for l in (J/"phase56/layers-a/pool-299-0.edges").read_text().splitlines()}
old_shore={x for x,y in seed if x^y==128}
lower={(x,y) for x,y in seed if y<128}
opposite={(x-128,y-128) for x,y in seed if x>=128}
def decode(e):return (e//8,(e//8)^(1<<(e%8)))
edits=json.loads((J/"phase57/layers/facet-0.json").read_bytes())[1]
one,two=({decode(x) for x in v} for v in edits)
new=(lower|one)-two if two<=lower and not(one&lower) else (lower|two)-one
assert len(lower)==len(new)==299 and lower!=new
edges,cols,squares=cube(7)
lookup={e:j+1 for j,e in enumerate(edges)}
vertical=[449+j for j in range(128)]
def display(L,chosen,V):
    return [list(x) for x in sorted(L|{(x+128,y+128) for x,y in chosen}|{(x,x+128) for x in V})]
def make(L,axis,ncross):
    nc=Counter(576)
    words=[nc.add(col) for col in [*cols,vertical]]
    targets=[(88 if i==axis else 85)-sum(x^y==1<<i for x,y in L) for i in range(7)]+[ncross]
    assert all(0<t<=64 for t in targets[:7])
    base=[[-v for v in q] for q in squares]+[[-lookup[x,y],-vertical[x],-vertical[y]] for x,y in sorted(L)]
    return base+nc.clauses+pins(words,targets),nc
def run():
    costs=[]; start=time.process_time()
    assert audit([list(e) for e in new],7,299)["accepted"]
    axis=next(i for i in range(7) if sum(x^y==1<<i for x,y in lower)+sum(x^y==1<<i for x,y in opposite)==88)
    cls,nc=make(lower,axis,84)
    ass=[False]*(nc.top+1)
    for e in opposite:ass[lookup[e]]=True
    for x in old_shore:ass[vertical[x]]=True
    for keys,carry,out in nc.gates:
        s=sum(ass[k] for k in keys);ass[out]=(s>=2) if carry else bool(s%2)
    assert all(any(ass[abs(l)]==(l>0) for l in c) for c in cls)
    assert audit(display(lower,opposite,old_shore),8,682)["accepted"]
    for name,L in [("seed",lower),("outside",new)]:
        for a in range(7):
            st=time.process_time();clauses,c=make(L,a,85)
            with Glucose4(bootstrap_with=clauses) as s:
                s.set_phases([lookup[e] if e in opposite else -lookup[e] for e in edges]+[v if x in old_shore else -v for x,v in enumerate(vertical)])
                s.conf_budget(25000);timer=threading.Timer(3.0,s.interrupt);timer.start()
                try:ans=s.solve_limited(expect_interrupt=True)
                finally:timer.cancel();s.clear_interrupt()
                if ans is True:
                    m=set(s.get_model());raw=display(L,{e for e in edges if lookup[e] in m},{x for x,v in enumerate(vertical) if v in m})
                    verified=audit(raw,8,683)
                    assert verified["accepted"] and sorted(verified["direction_counts_lsb_first"])==[85]*7+[88]
                    (HERE/"witness683.json").write_text(json.dumps(raw)+"\n")
                if ans is False:
                    (HERE/f"{name}-{a}.cnf").write_bytes(dimacs(c.top,clauses))
                costs.append(dict(layer=name,axis=a,status={None:"UNKNOWN",False:"UNSAT",True:"SAT"}[ans],
                    conflicts=s.accum_stats()["conflicts"],budget=25000,cpu_s=round(time.process_time()-st,4),
                    cnf_sha256=hashlib.sha256(dimacs(c.top,clauses)).hexdigest()))
            print(name,a,costs[-1]["status"],costs[-1]["cpu_s"],flush=True)
    (HERE/"receipt.json").write_text(json.dumps({"cases":costs,"cpu_s":time.process_time()-start,
       "variables":[448,128],"seed_control":682,"new_cnf_witness":any(r["status"]=="SAT" for r in costs)},indent=1)+"\n")
    print([(r["layer"],r["axis"],r["status"]) for r in costs],round(time.process_time()-start,2))
if __name__=="__main__":run()


