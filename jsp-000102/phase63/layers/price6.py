"""Price all ceilings of proper coordinate faces and the local two-column four-cube hulls."""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import argparse,gzip,sys,json,resource,time
from itertools import combinations
from math import gcd
from pathlib import Path
from sections import P,local,tables
from audit import read
sys.path.insert(0,str(P.parents[1]/'phase9/upper/.deps'))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack
E=[(x,x+2**i) for x in range(256) for i in range(8) if not x>>i&1]
I={e:k for k,e in enumerate(E)}
D=[(x^y).bit_length()-1 for x,y in E]
L=1<<22;slopes=[(a,b) for a in range(4) for b in range(4) if gcd(a,b)==1]
cap={2:3,3:9,4:24,5:56,6:132,7:304}
base=[];rhs=[]
for dim,f in cap.items():
    for axes in combinations(range(8),8-dim):
        mask=sum(1<<i for i in axes);sub={}
        for e,(x,y) in enumerate(E):
            if not(x^y)&mask:sub.setdefault(x&mask,[]).append(e)
        for v,positions in sorted(sub.items()):base.append([(e,1) for e in positions]);rhs.append(f)
def matrix(rows):
    a=[];b=[];v=[]
    for i,row in enumerate(rows):
        for e,w in row:a.append(i);b.append(e);v.append(w)
    return csr_matrix((v,(a,b)),shape=(len(rows),1024))
M=matrix(base)
def scope(g,a,b):
    add=[];limits=[];other=[k for k in range(8) if k not in (a,b)]
    for x,y in combinations(other,2):
        axes=(a,b,x,y);mask=sum(1<<k for k in axes)
        for m,root in zip(tables(g,axes),[v for v in range(256) if not v&mask]):
            grid=local(m)
            if grid is None:return None,None
            pos={k:[] for k in (x,y)}
            for k in (x,y):
                free=mask^(1<<k);subset=free
                while True:
                    v=root|subset;pos[k].append(I[v,v+(1<<k)])
                    if not subset:break
                    subset=(subset-1)&free
            for ax,by in slopes:
                maxsum=max(ax*z+by*t for z,t in enumerate(grid) if t>=0)
                if maxsum==8*(ax+by):continue
                add.append([(e,ax) for e in pos[x] if ax]+[(e,by) for e in pos[y] if by]);limits.append(maxsum)
    return add,limits
def main(names):
    start=time.monotonic();simple=json.loads((P/'sections.json').read_bytes())['checked'];out={}
    for name in names:
        g=read(name);old=[int(e in g) for e in E];s=[sum(v for v,z in zip(old,D) if z==i) for i in range(8)]
        fixed_dir_rows=[[(j,1) for j,k in enumerate(D) if k==d] for d in range(8)]
        records=[]
        for a,b,exclude in simple[name]['fixed_pairs']:
            if exclude is not None:continue
            ad,li=scope(g,a,b);assert ad is not None
            ax=ad+fixed_dir_rows;cs=rhs+li+s;rows=base+ax
            limits=[(v,v) if d in (a,b) else (0,1) for v,d in zip(old,D)]
            sol=linprog(-np.ones(1024),A_ub=vstack((M,matrix(ax)),format='csr'),b_ub=cs,bounds=limits,method='highs')
            if not sol.success:
                # The numerical optimum is used solely to discover a certificate.
                records.append([a,b,None,sol.status,[]]);continue
            weights=[max(0,round(-v*L)) for v in sol.ineqlin.marginals];cost=sum(v*w for v,w in zip(cs,weights))
            column=[L]*1024
            for row,w in zip(rows,weights):
                if w:
                    for e,coef in row:column[e]-=w*coef
            cost+=sum((v*on if d in (a,b) else max(0,v)) for v,on,d in zip(column,old,D))
            cert=[[i,w] for i,w in enumerate(weights) if w] if cost<683*L else []
            records.append([a,b,cost,round(-sol.fun,5),cert])
        out[name]=records
        print(name,len(records),sum(bool(r[4]) for r in records),flush=True)
    z=dict(proofs=out,den=L,cpu=round(time.process_time(),3),elapsed=round(time.monotonic()-start,3),
           peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    (P/'prices-six.json.gz').write_bytes(gzip.compress(json.dumps(z,separators=(',',':')).encode(),mtime=0))
    print(z['cpu'],z['elapsed'],flush=True)
if __name__=='__main__':
    if sys.argv[1:] not in ([],['cap18']):raise SystemExit('archived price chart is cap18')
    main(['cap18'])
