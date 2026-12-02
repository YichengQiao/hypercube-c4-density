"""Find reusable rational upper certificates and explicitly realize nearby two-layer graphs."""
import os
for key in ["OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"]:
    os.environ[key]="1"
import argparse
import gzip
import json
from pathlib import Path
import resource
import sys
import time
from itertools import combinations

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
sys.path.insert(0,str(J/"phase9/upper/.deps"))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, vstack
sys.path.insert(0,str(HERE))
from geometry import inputs, edge_list, all_squares, graph, family_bound, verify_graph
E=edge_list(7)
Q=all_squares(7,E)
QIDS={e:i for i,e in enumerate(E)}
F=np.array(Q)
ONE=np.ones(len(E))
D=65536


def refined(fixed,R,cert,den):
    edges=edge_list(7)
    squares=all_squares(7,edges)
    lo=np.zeros(len(edges),dtype=np.int64)
    for i,z in cert:lo[F[i]]+=z
    slack=np.maximum(den-lo,0)
    wt=np.zeros((128,128),dtype=np.int64)
    for e,(a,b) in enumerate(edges):
        if (a,b) in fixed:wt[a,b]=wt[b,a]=slack[e]
    ins=np.array(sorted(R));out=np.array(sorted(set(range(128))-R))
    current=3*sum(z for _,z in cert)+slack.sum()-wt[np.ix_(ins,ins)].sum()//2
    inner=wt[np.ix_(np.arange(128),ins)].sum(axis=1)
    value0=current-inner[out]
    p=np.array(list(combinations(out,2)))
    winner=(int(value0.max()),sorted(R|{int(out[np.argmax(value0)])}))
    m=0
    for v in ins:
        val=current+inner[v]-inner[p[:,0]]-inner[p[:,1]]+wt[v,p[:,0]]+wt[v,p[:,1]]-wt[p[:,0],p[:,1]]
        b=int(np.argmax(val));m=max(m,int(val[b]))
        if val[b]>winner[0]:
            winner=int(val[b]),sorted((R-{int(v)})|set(map(int,p[b])))
    # O(3486*44) two-deletion relaxation: drop the nonnegative cost
    # of actual edges between the three new cross positions.
    u,v=np.array(list(combinations(ins,2))).T
    inc=inner[out][None,:]-wt[np.ix_(u,out)]-wt[np.ix_(v,out)]
    bound2=current+inner[u]+inner[v]-wt[u,v]-np.partition(inc,2,axis=1)[:,:3].sum(axis=1)
    return [int(value0.max())//den, m//den, int(bound2.max())//den],winner[1]


def candidate(side, index, target):
    base, others, ref=inputs(side,index)
    original=sorted(ref)
    outside=sorted(set(range(128))-ref)
    old_is=np.array([x in ref and y in ref and (x,y) in base for x,y in E])
    r,c,val=[],[],[]
    for i,sq in enumerate(Q):
        for e in sq:
            r.append(e);c.append(i);val.append(-1)
    for e in range(len(E)):
        r.append(e);c.append(len(Q)+e);val.append(-1)
    for k,x in enumerate(original):
        for e,(a,b) in enumerate(E):
            if old_is[e] and x in (a,b):
                r.append(len(E)+k);c.append(len(Q)+e);val.append(1)
        r.append(len(E)+k);c.append(len(Q)+len(E));val.append(-1)
    rows=len(E)+len(ref)
    lhs=coo_matrix((val,(r,c)),shape=(rows,len(Q)+len(E)+1)).tocsr()
    rhs=np.r_[-np.ones(len(E)),np.zeros(len(ref))]
    cost=np.r_[3*np.ones(len(Q)),1-old_is.astype(int),target]
    res=linprog(cost,A_ub=lhs,b_ub=rhs,bounds=(0,None),method="highs")
    assert res.success
    # The physical verifier recomputes all positive-part residuals from y alone.
    prices=np.rint(D*res.x[:len(Q)]).astype(int).tolist()
    cert=[[i,int(z)] for i,z in enumerate(prices) if z]
    upper=family_bound(base,ref,cert,D,8)
    tighter,top=refined(base,ref,cert,D)
    return {"side":side,"index":index,"objective_h":target,"denominator":D,"prices":cert,"bounds":upper,
            "refined012":tighter,"worst_shore01":top}


def realization(side,index):
    fixed,free,R=inputs(side,index)
    inside=sorted(R)
    outside=sorted(set(range(128))-R)
    common=fixed & free
    adj=np.zeros((128,128),dtype=np.int16)
    for x,y in common:adj[x,y]=adj[y,x]=1
    p=np.array(list(combinations(outside,2)))
    n0=sum((x in R and y in R) for x,y in common)
    de=np.sum(adj[:,inside],axis=1)
    best=999;best_c=None
    for x in outside:
        total=n0+int(de[x])
        if total<best:best,best_c=total,R|{x}
    for v in inside:
        val=n0-de[v]+de[p[:,0]]+de[p[:,1]]-adj[v,p[:,0]]-adj[v,p[:,1]]+adj[p[:,0],p[:,1]]
        a=int(np.argmin(val))
        if val[a]<best:best,best_c=int(val[a]),(R-{v})|set(map(int,p[a]))
    real=graph(fixed,free,best_c,side)
    assert len(real)==683-best and verify_graph(real)[4]==0
    return sorted(real)


if __name__=="__main__":
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    ap=argparse.ArgumentParser()
    ap.add_argument("--all",action="store_true")
    args=ap.parse_args()
    start=time.monotonic()
    targets=[(1,29),(0,17),(0,1),(1,84),(0,32),(1,11)]
    if args.all:
        targets=[(side,i) for side,n in [(0,46),(1,87)] for i in range(1,n)]
    data=[]
    best=None
    exact=[]
    for side,i in targets:
        cand=realization(side,i)
        if best is None or len(cand)>len(best[0]):best=cand,side,i
        exact.append([side,i,len(cand)])
        for target in (1,):
            row=candidate(side,i,target);data.append(row)
    log={"checked":{"prices":data,"attained_by_index":exact,"best":[len(best[0]),*best[1:]]},
         "cpu":time.process_time(),"wall":time.monotonic()-start,"peak_KiB":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    prefix="" if args.all else "pilot-"
    (HERE/(prefix+"prices.json.gz")).write_bytes(gzip.compress((json.dumps(log,separators=(",",":"))+"\n").encode(),mtime=0))
    (HERE/(prefix+"winner.edges")).write_text("".join(f"{a} {b}\n" for a,b in best[0]))
    print("cases, best, coverage",len(data),log["checked"]["best"],[[x["side"],x["index"],x["bounds"][:4]] for x in data[:6]],"cpu",log["cpu"],"peak",log["peak_KiB"])
