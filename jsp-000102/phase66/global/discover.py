"""Search a rational separation among physical one-shore stars in the five residual orbits."""
from itertools import permutations,product,combinations
from collections import defaultdict, Counter
from math import comb
from pathlib import Path
import json, time, os, sys
import signed
from cover import flow
D=Path(__file__).resolve().parent
os.environ['OMP_NUM_THREADS']='1'
os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path.insert(0,str(D.parents[1]/'phase9/upper/.deps'))
import numpy as np
from scipy.sparse import coo_matrix,hstack
from scipy.optimize import linprog

def tail():
    seen=set()
    for e,L,r,terms,m in signed.configurations(False,True):
        if e!=4 or any(m[2*i+1]!=(6 if i<4 else 1) for i in (1,2,3,5,6,7)):continue
        if flow(terms,m)[0]!=68:continue
        sb={j if i==4 else i for h,(i,j) in enumerate(L) if h in r[4][0]}
        key=(len(sb&{1,2,3}),len(sb&{5,6,7}))
        if key in seen:continue
        seen.add(key)
        loss=[(i,j,int(b in r[i][0]),int(b in r[j][0])) for b,(i,j) in enumerate(L)]
        yield key,loss,m

def get(c):
    roots={0,15,240}
    key,loss,m=c
    mark={(i,j,s,t) for i,j,s,t in loss}
    v6=lambda i,j,s,t:(sum(x>>i&1==s and x>>j&1==t for x in roots),(i,j,s,t) in mark)
    group=[]
    for p,q in product(permutations((1,2,3)),permutations((5,6,7))):
        rot=(0,*p,4,*q)
        pmap=[sum((x>>i&1)<<j for i,j in enumerate(rot)) for x in range(256)]
        img={(min(rot[i],rot[j]),max(rot[i],rot[j]),s if rot[i]<rot[j] else t,t if rot[i]<rot[j] else s) for i,j,s,t in mark}
        if img==mark: group.append(pmap)
    pos=defaultdict(list)
    labels=[]; eq=[]; rhs=[];ids={};cols=[];verts=[];ix=[];jx=[];ws=[]
    def reg(tag,u,a,b,sgn=0):
        if (tag,u,a) in ids:return
        orbit={(g[u],g[a]) for g in group}
        j=len(labels); labels.append([tag,u,a]);rhs.append(b*len(orbit));eq.append(sgn==0)
        ids.update({(tag,*t):j for t in orbit})
    for v in range(256):
        if v.bit_count()%2==0:reg('vertex',0,v,1)
    for i in range(8):
        reg('axis',1<<i,0,88 if i==0 else 85)
        for s in (0,1):reg('omit',1<<i,s<<i,m[2*i+s])
    for u in range(256):
        n=u.bit_count()
        if n not in (2,3,4,5,6):continue
        for a in range(256):
            if a&u:continue
            if n in (2,3):reg('clique',u,a,1,1)
            if n in (4,5,6):reg('edges',u,a,{4:24,5:56,6:132}[n],1)
            if n==6:
                i,j=[k for k in range(8) if not u>>k&1]
                k,r=v6(i,j,a>>i&1,a>>j&1)
                reg('stars',u,a,158-3*((k+1)//2)-3*r)
                reg('full',u,a,k+(k%2)+2*r,1)
    at={}
    for v in range(256):
        if v.bit_count()%2:continue
        x=[(tag,u,j) for (tag,u,a),j in ids.items() if tag not in ('axis','omit','vertex') and (v&~u)==a]
        at[v]=x
    seen=set()
    for v in range(256):
      if v.bit_count()%2:continue
      for s in range(256):
        d=s.bit_count()
        if d not in (5,6,8) or (d==8)!=(v in roots) or (v,s) in seen:continue
        if any((v^r).bit_count()==2 and s&(v^r)==v^r for r in roots):continue
        seen.update((g[v],g[s]) for g in group); j=len(cols);cols.append((v,s)); verts.append(ids['vertex',0,v])
        terms=Counter({ids['vertex',0,v]:1})
        for i in range(8):
            if s>>i&1:terms[ids['axis',1<<i,0]]+=1
            elif d==6:terms[ids['omit',1<<i,v&(1<<i)]]+=1
        for tag,u,ir in at[v]:
            t=(s&u).bit_count()
            val=t if tag=='edges' else (comb(t,3)-(t==6) if tag=='stars' else int(t==u.bit_count()))
            if val:terms[ir]+=val
        for i,w in terms.items():
            ix.append(i);jx.append(j);ws.append(w)
    A=coo_matrix((ws,(ix,jx)),shape=(len(labels),len(cols))).tocsr()
    eq=np.array(eq);rhs=np.array(rhs)
    Z=hstack((A[eq],np.zeros((sum(eq),1))))
    N=hstack((A[~eq],-np.ones((sum(~eq),1))))
    st=time.process_time()
    ans=linprog([0]*len(cols)+[1],A_ub=N,b_ub=rhs[~eq],A_eq=Z,b_eq=rhs[eq],bounds=(0,None),method='highs-ipm',options={'threads':1,'time_limit':10 if key==(2,2) else 2.5})
    print(key,A.shape,'status',ans.status,ans.fun,'cpu',time.process_time()-st,flush=True)
    if not ans.success or ans.fun<1e-8:return
    y=np.empty(len(rhs));y[eq]=ans.eqlin.marginals;y[~eq]=ans.ineqlin.marginals
    for den in (5,10,32,100,300,1000,10000,100000,1000000):
        w=np.rint(y*den).astype(np.int64);w[~eq]=np.minimum(w[~eq],0)
        lhs=np.asarray(w@A).ravel()
        for i in set(verts):
            w[i]-=max(p for p,j in zip(lhs,verts) if i==j)
        if max(w@A)<=0 and w@rhs>0:
            result=dict(loss=loss,demands=m,gap=int(w@rhs),prices=[])
            for (tag,u,a),i in sorted(ids.items()):
                if tag!='vertex' and w[i]:result['prices'].append([tag,u,a,int(w[i])])
            (D/f'price-{key[0]}{key[1]}.json').write_text(json.dumps(result,separators=(',',':'))+'\n');break

if __name__=='__main__':
    for c in tail():
        if not sys.argv[1:] or ''.join(map(str,c[0])) in sys.argv[1:]:get(c)

