"""Horizontal slot totals over the translation orbits, without assuming periodic layers."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import json, gzip, sys, os, time
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
HERE=Path(__file__).resolve().parent
def basechart(m,group,caps):
    slots=[(x,k) for k in range(7) for x in range(128) if not x>>k&1]
    orbit={};orbits=[]
    for s in slots:
        if s in orbit:continue
        x,k=s;o={((x^v)&~(1<<k),k) for v in group}
        assert len(o)==8
        idx=len(orbits);orbits.append(sorted(o))
        orbit.update({t:idx for t in o})
    assert len(orbits)==56
    bounds=[]
    for o in orbits:
        x,k=o[0];u=min(1,(m>>x&1)+(m>>(x|1<<k)&1));bounds.append((0,8*(1+u)))
    rows=[];names=[]
    def add(row,b,label):rows.append((dict(row),b));names.append(label)
    for k in range(7):
        cs={i:1 for i,o in enumerate(orbits) if o[0][1]==k};add(cs,85,[0,k,1]);add({i:-1 for i in cs},-85,[0,k,-1])
    for d in range(2,7):
        for ds in combinations(range(7),d):
            dirs=sum(1<<k for k in ds)
            offsets=[sum(1<<k for i,k in enumerate(ds) if z>>i&1) for z in range(1<<d)]
            for v in range(128):
                if v&dirs or any(((v^t)&~dirs)<v for t in group):continue
                mask=sum((m>>(v|q)&1)<<n for n,q in enumerate(offsets));u=mask.bit_count()
                pos=[(v|q,k) for q in offsets for k in ds if not (v|q)>>k&1]
                if d<=4:b=caps[d][mask]
                elif d==5:b=min(112,100+u)
                else:b=min(264,240+u)
                add(Counter(orbit[q] for q in pos),8*b,[d,dirs,v])
    return rows,bounds,names,orbits
def read():
    from screen import entries
    caps=entries();caps[1]=[1,2,2,2];return caps
def main():
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    cases=json.loads(gzip.decompress((HERE/"periods.json.gz").read_bytes()))["charts"]
    screen=json.loads((HERE/"screen.json").read_bytes())["rows"]
    caps=read();start=time.process_time()
    for i,(m,w,h,a) in enumerate(cases):
        if screen[i][0]:continue
        rows,box,names,orbs=basechart(int(m,16),h,caps)
        mat=csr_matrix([[r.get(j,0) for j in range(56)] for r,b in rows]);rhs=[b for r,b in rows]
        lp=linprog(np.zeros(56),A_ub=mat,b_ub=rhs,bounds=box,method="highs")
        print(i,len(rows),lp.status,round(time.process_time()-start,3),flush=True)
if __name__=="__main__":
    sys.path.insert(0,str(HERE.parents[1]/"phase9/upper/.deps"))
    main()
