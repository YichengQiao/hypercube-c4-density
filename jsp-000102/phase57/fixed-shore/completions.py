"""Try every way of keeping the 84 old vertical edges and adding one across the same cut."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import time
import warnings

import packing
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix
HERE=Path(__file__).resolve().parent

def setup():
    old=[tuple(map(int,r.split())) for r in (HERE.parents[1]/"phase56/layers-a/pool-299-0.edges").read_text().splitlines()]
    points={x for x,y in old if x^y==128}
    assert len(old)==682 and len(points)==84
    return points,[{(x%128,y%128) for x,y in old if x//128==y//128==s} for s in range(2)]

def go(s,old,S,z,sec=1.0):
    shore=S|{z}
    top=sorted((x,x|1<<i) for i in range(7) for x in range(128) if not x>>i&1
               if (x,x|1<<i) not in old or not (x in shore and (x|1<<i) in shore))
    idx={e:k for k,e in enumerate(top)};fs=[];names=[]
    for x in range(128):
        for j,i in combinations(range(7),2):
            a=x|1<<i;b=x|1<<j;c=a|b
            if x in (a,b):continue
            q=[(x,a),(x,b),(a,c),(b,c)]
            if all(e in idx for e in q):
                fs.append([idx[e] for e in q]);names.append((x,i,j))
    A=lil_matrix((len(top),len(fs)),dtype=np.int8)
    for k,q in enumerate(fs):
        for e in q:A[e,k]=1
    M=A.tocsr();obj=-np.ones(len(fs));target=len(top)-298
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        lp=linprog(obj,A_ub=M,b_ub=np.ones(len(top)),bounds=(0,1),
                   method="highs",options={"threads":1})
        chosen=[]
        if lp.success and -lp.fun>=target-1e-7:
            ip=milp(obj,integrality=np.ones(len(fs)),bounds=Bounds(0,1),
                constraints=LinearConstraint(M,0,1),options={"threads":1,"time_limit":sec,"mip_abs_gap":0.01})
            if ip.x is not None:chosen=[i for i,x in enumerate(ip.x) if x>0.5]
    assert len({t for k in chosen for t in fs[k]})==4*len(chosen)
    return {"side":s,"added":z,"eligible":len(top),"lp_packing":round(-lp.fun,5) if lp.success else None,
            "target":target,"closed":len(chosen)>=target,"packed":[names[i] for i in chosen]}
if __name__=="__main__":
    S,facets=setup();st=time.process_time();w=time.monotonic();out=[]
    if "--finish" in __import__("sys").argv:
        initial=json.loads((HERE/"completions.json").read_bytes())
        for row in initial["cases"]:
            z=row["added"];s=row["side"]
            out.append(row if row["closed"] else go(s,facets[s],S,z,15.0))
        result={"cases":out,"cpu_s":time.process_time()-st,"wall_s":time.monotonic()-w}
        (HERE/"finished.json").write_text(json.dumps(result,separators=(",",":"))+"\n")
        print("finished",sum(r["closed"] for r in out),result["cpu_s"]);raise SystemExit
    for s,L in enumerate(facets):
        for z in sorted(set(range(128))-S):
            out.append(go(s,L,S,z))
        print(s,Counter(row["closed"] for row in out),time.process_time()-st,flush=True)
    report={"cases":out,"cpu_s":time.process_time()-st,"wall_s":time.monotonic()-w}
    (HERE/"completions.json").write_text(json.dumps(report,separators=(",",":"))+"\n")


