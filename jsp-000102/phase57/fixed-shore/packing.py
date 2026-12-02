"""Packing intact squares after fixing one 299-edge facet and a particular shore of 85 vertices."""
from pathlib import Path
from itertools import combinations
import json
import sys
import time
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
sys.path.insert(0,str(J/"phase9/upper/.deps"))
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix

def instance(side):
    graph=[tuple(map(int,r.split())) for r in (HERE.parent/"layers/one-square.edges").read_text().splitlines()]
    shore={x for x,y in graph if (x^y)==128}
    fixed={(x%128,y%128) for x,y in graph if x//128==y//128==side}
    edges=[(x,x|1<<i) for x in range(128) for i in range(7) if not x>>i&1]
    allowed=[e for e in edges if not(e in fixed and set(e)<=shore)]
    idx={e:k for k,e in enumerate(allowed)}
    fs=[]
    for x in range(128):
        for i,j in combinations(range(7),2):
            a,b=1<<i,1<<j
            if x&(a|b):continue
            q=[(x,x|a),(x,x|b),(x|a,x|a|b),(x|b,x|a|b)]
            if all(e in idx for e in q):fs.append([idx[e] for e in q])
    return allowed,fs
def scan(s):
    es,fs=instance(s)
    A=lil_matrix((len(es),len(fs)),dtype=np.int32)
    for i,q in enumerate(fs):
        for e in q:A[e,i]=1
    mat=A.tocsr()
    ones=np.ones(len(es))
    ans=linprog(-np.ones(len(fs)),A_ub=mat,b_ub=ones,bounds=(0,1),method="highs")
    assert ans.success
    ip=milp(-np.ones(len(fs)),integrality=np.ones(len(fs)),bounds=Bounds(0,1),
      constraints=LinearConstraint(mat,0,1),options={"time_limit":5})
    chosen=[i for i,x in enumerate(ip.x) if x>0.5] if ip.x is not None else []
    used=[e for i in chosen for e in fs[i]]
    assert len(set(used))==len(used)
    return {"side":s,"eligible_edges":len(es),"intact_squares":len(fs),"lp":-ans.fun,
        "disjoint":len(chosen),"implied_upper":len(es)-len(chosen),"chosen":chosen}
if __name__=="__main__":
    start=time.process_time()
    result=[scan(s) for s in range(2)]
    print(json.dumps({"cases":result,"cpu_s":round(time.process_time()-start,3)}))

