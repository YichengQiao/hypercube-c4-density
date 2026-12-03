"""Share the 192 physical horizontal-slot occupancies across every projected face.
Discovery uses HiGHS. check mode prices explicit bounds using only Python integers.
"""
from pathlib import Path
from itertools import combinations
from functools import cache
import json,sys,time,os
D=Path(__file__).resolve().parent;J=D.parents[1]
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
@cache
def geometry():
    cap=[[]]+[list(map(int,r.split())) for r in (J/'phase63/transfer/caps.txt').read_text().splitlines()]
    es=[(i,x,x^(1<<i)) for i in range(6) for x in range(64) if not x>>i&1]
    faces=[]
    for n in (2,3,4):
        for T in combinations(range(6),n):
            bits=sum(1<<i for i in T)
            for u in range(64):
                if u&bits: continue
                points=[x for x in range(64) if x&~bits==u]
                sz=[k for k,(i,x,y) in enumerate(es) if i in T and x&~bits==u]
                faces.append((points,sz,cap[n]))
    return es,faces
def model(W,e):
    es,faces=geometry()
    support=[[j for j,(k,x,y) in enumerate(es) if k==i] for i in range(6)]+[idx for pts,idx,table in faces]
    tariff=e+[table[sum((W>>x&1)<<k for k,x in enumerate(pts))] for pts,idx,table in faces]
    hi=[1+bool(W&(1<<x|1<<y)) for i,x,y in es]
    return support,tariff,hi
def dual(v,rows,b,upper):
    den,prices=v
    assert den>0 and all(0<=i<len(rows) and cost>0 for i,cost in prices)
    cover=[0]*len(upper);bound=0
    for i,w in prices:
        bound+=w*b[i]
        for j in rows[i]:cover[j]+=w
    return bound+sum(max(0,den-a)*cap for a,cap in zip(cover,upper)),den
def main(search):
    data=json.loads((D/'physical.json').read_bytes());out=D/'prices.json'
    t=time.process_time()
    if search:
        sys.path.insert(0,str(J/'phase9/upper/.deps'))
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import csr_matrix
        cert=[];A=None
    else:cert=json.loads(out.read_bytes())['certificates']
    results=[]
    for i,r in enumerate(data):
        W=int(r['holes']);e=r['degrees'];S,b,upper=model(W,e)
        if search:
            if A is None:
                a=np.zeros((len(S),len(upper)),dtype='float64')
                for j,idx in enumerate(S):a[j,idx]=1
                A=csr_matrix(a)
            lp=linprog(-np.ones(len(upper)),A_ub=A,b_ub=b,bounds=list(zip([0]*len(upper),upper)),method='highs')
            assert lp.success
            found=None
            if -lp.fun<sum(e)-1e-6:
                for den in [1,2,3,4,6,12,24,60,120,5040,1000000]:
                    charges=[(j,round(-den*w)) for j,w in enumerate(lp.ineqlin.marginals) if round(-den*w)>0]
                    candidate=(den,charges)
                    bound,k=dual(candidate,S,b,upper)
                    if bound<sum(e)*k:found=candidate;break
                assert found
            cert.append(found)
        v=cert[i]
        if v:
            bound,n=dual(v,S,b,upper);assert bound<n*sum(e);results.append([i,bound,n])
    if search:out.write_text(json.dumps(dict(certificates=cert,excluded=results,cpu_seconds=round(time.process_time()-t,3)),separators=(',',':'))+'\n')
    else:assert results==json.loads(out.read_bytes())['excluded']
    print('excluded',len(results),'unresolved',sorted(set(range(len(data)))-{r[0] for r in results}),'cpu',round(time.process_time()-t,3))
if __name__=='__main__':main('--discover' in sys.argv)

