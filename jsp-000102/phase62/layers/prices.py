"""Discover small rational packing prices for entire-column neighborhoods."""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[key]='1'
from pathlib import Path
import gzip,json,sys,time,resource
from search import P,E,Q,get
sys.path.insert(0,str(P.parents[1]/'phase9/upper/.deps'))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
EDGE={e:i for i,e in enumerate(E)}
DIR=[(x^y).bit_length()-1 for x,y in E]
rows=[[EDGE[e] for e in q] for q in Q]+[[k for k in range(1024) if DIR[k]==i] for i in range(8)]
ix=[(j,e) for j,R in enumerate(rows) for e in R]
mat=csr_matrix((np.ones(len(ix)),([j for j,e in ix],[e for j,e in ix])),shape=(1800,1024))
def main():
    D=1<<20;tic=time.monotonic();receipt=json.loads((P/'boards.json').read_bytes())['checked'];answer={}
    for name in ['source-one','source-twentytwo','best-z0','best-z9']:
        g=get(P/(name+'.edges'));stats=receipt[name];caps=[3]*1792+stats['dirs'];old=[int(e in g) for e in E]
        out=[];nr=0;failed=[]
        for s,_,_,simple in sorted(stats['rows'],key=lambda r:(-r[0].bit_count(),r[0])):
            if s.bit_count()>5 or simple or any((s|u)==u for u,*_ in out):continue
            bounds=[(0,1) if s>>i&1 else (v,v) for i,v in zip(DIR,old)]
            lp=linprog(-np.ones(1024),A_ub=mat,b_ub=caps,bounds=bounds,method='highs')
            assert lp.success,(s,lp.message)
            nr+=1
            weights=[max(0,round(-v*D)) for v in lp.ineqlin.marginals]
            current=[D]*1024;cost=sum(a*b for a,b in zip(caps,weights))
            for k,w in enumerate(weights):
                if w:
                    for e in rows[k]:current[e]-=w
            cost+=sum(max(v,0) if s>>d&1 else on*v for d,v,on in zip(DIR,current,old))
            if cost<683*D:
                out.append([s,cost,[[k,z] for k,z in enumerate(weights) if z]])
            else:failed.append([s,round(-lp.fun,5)])
        answer[name]=dict(tested=nr,proofs=out,open_relaxations=failed)
        print(name,nr,len(out),len(failed),flush=True)
    u=resource.getrusage(resource.RUSAGE_SELF)
    data=dict(den=D,proofs=answer,cpu=round(time.process_time(),3),wall=round(time.monotonic()-tic,3),peak_KiB=u.ru_maxrss)
    (P/'prices.json.gz').write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
    print(data['cpu'],data['wall'],flush=True)
if __name__=='__main__':main()
