"""Find separating integer tariffs on physical Q3 addresses; discovery uses HiGHS."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
from collections import Counter
from itertools import combinations
import gzip,json,sys, time
from pathlib import Path
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parents[1]/'phase9/upper/.deps'))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack
import gram,exact,boards446
def atoms():
    rows=[]
    for T in combinations(range(8),3):
        bits=sum(1<<i for i in T)
        for base in range(256):
            if base&bits or any((x&~bits)==base for x in boards446.ROOT):continue
            labels={2*i+((base>>i)&1) for i in range(8) if i not in T}
            rows.append([int(u in labels and v in labels) for u,v in exact.E])
    return np.array(rows,dtype=np.int32)
def instances():
    H=[];ids=[]
    for j,g,w,cs in json.loads(gzip.decompress((D/'exact-pairs.json.gz').read_bytes())):
        for ix,c in enumerate(cs):
            h,d=gram.projection(w,c)
            H.append(h);ids.append((j,ix))
    return np.array(H,dtype=np.int32),ids
def main(maxcpu):
    st=time.process_time()
    A=atoms();H,ids=instances();a=csr_matrix(A.T)
    # L1 miss over all pair counts; upper bound one per distinct physical Q3.
    from scipy.sparse import eye,vstack
    I=eye(112,format='csc')
    a=hstack((a,I,-I)).tocsr()
    c=[0]*len(A)+[1]*224
    bounds=[(0,1)]*len(A)+[(0,None)]*224
    left=np.ones(len(H),dtype=bool)
    seen=set();proof=[];feasible=[];start=time.process_time();rng=np.random.default_rng(6700)
    order=rng.permutation(len(H))
    existing=D/'cuts.json'
    if existing.exists():
        for y in json.loads(existing.read_bytes())['vectors']:
            y=np.array(y,dtype=np.int32)
            cutoff=np.sort(A@y)[-34:].sum()
            left &= H@y<=cutoff
            proof.append(y.tolist())
    for idx in order:
        if not left[idx]:continue
        if time.process_time()-st>maxcpu:break
        s=linprog(c,A_eq=a,b_eq=H[idx],bounds=bounds,method='highs-ds',options=dict(threads=1,time_limit=0.22))
        if not s.success:continue
        if s.fun<1e-6:
            feasible.append(int(idx));continue
        f=False
        for den in (1,4,8,16,32,128,512,4096):
            y=np.rint(s.eqlin.marginals*den).astype(np.int32)
            cutoff=np.sort(A@y)[-34:].sum()
            if H[idx]@y>cutoff:
                n=np.sum(left); left &= H@y<=cutoff
                proof.append(y.tolist());f=True;break
        if not f:continue
    uniq={ids[k][0] for k in np.where(left)[0]}
    stat=dict(vectors=proof,remaining=int(np.sum(left)),remaining_orbits=len(uniq),exploratory_LP_feasible=len(feasible))
    existing.write_text(json.dumps(stat,separators=(',',':'))+'\n')
    print('cuts, survivors, orbits, CPU',len(proof),np.sum(left),len(uniq),time.process_time()-st,flush=True)
if __name__=='__main__':main(float(sys.argv[1]) if len(sys.argv)>1 else 12.)

