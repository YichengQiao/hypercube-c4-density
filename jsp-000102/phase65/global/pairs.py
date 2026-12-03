"""Fixed-normal-pair obstruction and positive integer marginal controls for 448 profile A."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,json,sys,time
HERE=Path(__file__).resolve().parent
P=list(combinations(range(8),2));T=list(combinations(range(8),3))
def endpoints(extra):
    # 448 has two four-axis column types; axis zero is heavy without loss.
    if extra==0:
        for leaves in combinations(range(1,8),5):
            last=tuple(sorted(set(range(1,8))-set(leaves)))
            yield {(0,j):1 for j in leaves}|{last:1}
    else:yield {tuple(sorted((extra,j))):1 for j in range(1,8) if j!=extra}
def system(extra,loss):
    e=[88]+[85]*7;L=[sum(v for p,v in loss.items() if i in p) for i in range(8)]
    m=[(8*v-639-z)//5 for v,z in zip(e,L)]
    H=[491-6*v+4*mk for v,mk in zip(e,m)]
    assert sum(H)==102 and sum(m)==68 and sum(loss.values())==6 and L[extra]>=5
    bounds={}
    for i,j in P:
        z=loss.get((i,j),0);cross=(i<4)!=(j<4)
        # m_ij=H_i+H_j-H_ij-23+3*cross+3*z.
        # also m_ij<=1+2*cross+2*z by positivity of the final odd signed-face count.
        top=H[i]+H[j]-23+3*int(cross)+3*z
        bounds[i,j]=(max(0,top-1-2*int(cross)-2*z),top)
    return H,bounds
def valid(H,lim,w):
    assert len(w)==56 and all(isinstance(z,int) and 0<=z<=29 for z in w)
    assert sum(w)==34 and all(sum(z for t,z in zip(T,w) if i in t)==H[i] for i in range(8))
    assert all(lo<=sum(z for t,z in zip(T,w) if i in t and j in t)<=hi for (i,j),(lo,hi) in lim.items())
def solve(H,lim):
    import os
    os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
    sys.path.insert(0,str(HERE.parents[1]/'phase9/upper/.deps'))
    import numpy as np
    from scipy.optimize import Bounds,LinearConstraint,milp
    M=np.array([[int(i in t) for t in T] for i in range(8)]+[[int(i in t and j in t) for t in T] for i,j in P])
    lo=H+[lim[p][0] for p in P];hi=H+[lim[p][1] for p in P]
    if any(a>b for a,b in zip(lo,hi)):return 'contradictory pair',None
    ans=milp(np.zeros(56),integrality=np.ones(56),bounds=Bounds(0,29),constraints=LinearConstraint(M,lo,hi),options={'time_limit':1,'threads':1})
    if ans.x is not None:
        w=[round(z) for z in ans.x];valid(H,lim,w);return 'integer',w
    return str(ans.message),None
def main(record):
    f=HERE/'pairs.json';prior=None if record else json.loads(f.read_bytes())['rows'];out=[];t=time.process_time()
    for extra in (0,1,4):
        for loss in endpoints(extra):
            H,lim=system(extra,loss)
            if record:s,w=solve(H,lim)
            else:
                r=prior[len(out)];s,w=r['status'],r['triples']
                if w is not None:valid(H,lim,w)
                elif s=='contradictory pair':assert any(lo>hi for lo,hi in lim.values())
            out.append(dict(extra=extra,positive_pairs=sorted([list(p) for p in loss]),status=s,triples=w))
    cpu=round(time.process_time()-t,4)
    if record:f.write_text(json.dumps(dict(rows=out,cpu_s=cpu),separators=(',',':'))+'\n')
    else:assert out==prior
    print(Counter(z['status'] for z in out),cpu)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');b=p.parse_args();main(b.record)
