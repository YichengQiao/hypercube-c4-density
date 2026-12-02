"""Find nonnegative physical Q3 slot prices, or test aggregate integrality."""
import json,gzip,sys,time,argparse
from itertools import combinations
from functools import lru_cache
from collections import Counter
from orbitlp import HERE,basechart,read
sys.path.insert(0,str(HERE.parents[1]/"phase9/upper/.deps"))
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import csr_matrix
import numpy as np
from local import geom
def table():
    cases=json.loads(gzip.decompress((HERE/"periods.json.gz").read_bytes()))["charts"]
    screen=json.loads((HERE/"screen.json").read_bytes())["rows"]
    return cases,[i for i in range(len(cases)) if screen[i][0]==0]
def mkrow(rows):
    return csr_matrix([[r.get(i,0) for i in range(56)] for r,b in rows]),np.array([b for r,b in rows])
def get(i):
    cases,_=table();q,w,p,a=cases[i];m=int(q,16)
    rows,box,labels,orbits=basechart(m,p,read())
    o={s:i for i,g in enumerate(orbits) for s in g}
    return m,p,rows,box,labels,o
def subfaces(m,p,o,d):
    edges,_=geom(d)
    for ds in combinations(range(7),d):
        mask=sum(1<<k for k in ds)
        for v in range(128):
            if v&mask or any(((v^t)&~mask)<v for t in p):continue
            xs=[v+sum(((z>>j)&1)<<k for j,k in enumerate(ds)) for z in range(1<<d)]
            local=sum(((m>>x)&1)<<j for j,x in enumerate(xs))
            js=[o[xs[x],ds[(x^y).bit_length()-1]] for x,y in edges]
            yield mask,v,local,js
@lru_cache(None)
def maxlayers(d):
    edges,faces=geom(d);n=len(edges);bits=[sum(1<<e for e in f) for f in faces]
    ok={m for m in range(1<<n) if all(m&f!=f for f in bits)}
    return [m for m in sorted(ok) if all((m|1<<i) not in ok for i in range(n) if not m>>i&1)]
@lru_cache(None)
def profile(m):
    layers=maxlayers(3);edges,_=geom(3)
    both=sum(1<<i for i,(x,y) in enumerate(edges) if (m>>x|m>>y)&1)
    values=set()
    for i,a in enumerate(layers):
        for b in layers[i:]:values.add((a|b,a&b&both))
    return np.array([[((a>>i)&1)+((b>>i)&1) for i in range(12)] for a,b in sorted(values)],dtype=float)
def price(mask,z):
    y=profile(mask);n=12
    r=linprog(np.r_[-z,1.],A_ub=np.column_stack((y,-np.ones(len(y)))),b_ub=np.zeros(len(y)),
          A_eq=np.array([[1.]*n+[0.]]),b_eq=[1.],bounds=(0,None),method="highs")
    assert r.success
    if r.fun>=-1.e-7:return
    for den in (6,12,24,60,120,420,2520,100000):
        w=np.rint(r.x[:n]*den).astype(int);v=int(np.max(y@w))
        if w@z>v+1.e-6:return w.tolist(),v
    raise ValueError("price rounding")
def refine(idx,integer):
    m,p,rows,box,names,o=get(idx);faces=list(subfaces(m,p,o,3));new=[];start=time.process_time()
    for t in range(30):
        mat,rhs=mkrow(rows)
        if integer:
            sol=milp(np.zeros(56),integrality=np.ones(56),bounds=Bounds(*np.array(box).T),constraints=LinearConstraint(mat,-np.inf,rhs),options={"time_limit":15})
        else:sol=linprog(np.zeros(56),A_ub=mat,b_ub=rhs,bounds=box)
        print(idx,t,len(rows),sol.status,round(time.process_time()-start,3),flush=True)
        if not sol.success:break
        hits=0
        for mask,v,q,js in faces:
            ans=price(q,sol.x[js]/8)
            if ans is None:continue
            w,b=ans;r=Counter()
            for col,c in zip(js,w):
                if c:r[col]+=c
            rows.append((dict(r),8*b));new.append([mask,v,w,b]);hits+=1
        if not hits:break
    (HERE/f"refine{idx}{'i' if integer else 'r'}.json").write_text(json.dumps(new,separators=(",",":"))+"\n")
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--integer",action="store_true");ap.add_argument("--chart",type=int,default=2613);a=ap.parse_args();refine(a.chart,a.integer)
