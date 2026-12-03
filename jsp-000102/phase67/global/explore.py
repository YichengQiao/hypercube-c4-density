"""Search a rational separation among physical one-shore stars in the five residual orbits."""
from itertools import permutations,product,combinations
from collections import defaultdict, Counter
from math import comb
from pathlib import Path
import json, time, os, sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'phase66/global'))
import signed
from support import cap5,cap6,records6
W5={'5a':(0,1,2,4),'5b':(0,0,1,2),'5c':(0,1,2,3),'5d':(0,1,4,10)}
W6={str(z):tuple(i+3+z*(i==3) for i in range(4)) for z in (-2,0,1,2,3,4)}

from cover import flow
D=Path(__file__).resolve().parent
os.environ['OMP_NUM_THREADS']='1'
os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path.insert(0,str(D.parents[1]/'phase9/upper/.deps'))
import numpy as np
from scipy.sparse import coo_matrix,hstack
from scipy.optimize import linprog

def get(c):
    from boards446 import ROOT,marks,maps,transform
    roots=set(ROOT)
    key,ell,m,boards=c
    actions=[pi for pi in maps() if transform(ell,pi)==ell and transform(m,pi)==m]
    group=[[sum((x>>i&1)<<j for i,j in enumerate(pi)) for x in range(256)] for pi in actions]
    v6=lambda i,j,s,t:(sum(x>>i&1==s and x>>j&1==t for x in roots),0)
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
            if n==5:
                k=sum(v&~u==a for v in roots)
                for tag,weight in W5.items():reg(tag,u,a,cap5(k,weight),1)
            if n==6:
                i,j=[k for k in range(8) if not u>>k&1]
                k,r=v6(i,j,a>>i&1,a>>j&1)
                reg('stars',u,a,158-3*((k+1)//2)-3*r)
                reg('full',u,a,k+(k%2)+2*r,1)
                for suffix,weight in W6.items():reg('6z'+suffix,u,a,cap6(k,0,weight),1)
    radial='--radial' in sys.argv
    if radial:
        for u in range(256):
            if u.bit_count() not in (4,5,6):continue
            for y in range(256):
                if y.bit_count()%2:reg('radial',u,y,1,1)
    neighbor='--neighbor' in sys.argv
    if neighbor:
        for u in [255]+[255^(1<<i) for i in range(8)]:
            q=u.bit_count()
            for y in range(256):
                if not y.bit_count()%2:continue
                for b in range(1,5):
                    limit=min(q,6 if any((x^y).bit_count()==1 for x in roots) else 7)
                    cap=max(t*(2*q-1-t)//2-b*t for t in range(limit+1))
                    reg('near'+str(b),u,y,cap,1)
    reg('mix',0,0,1)
    at={}
    for v in range(256):
        if v.bit_count()%2:continue
        x=[(tag,u,j) for (tag,u,a),j in ids.items() if tag not in ('axis','omit','vertex','mix','radial') and not tag.startswith('near') and (v&~u)==a]
        at[v]=x
    rad={}
    if radial:
        for v in at:
            for s in range(256):
                if s.bit_count() not in (5,6,8):continue
                t=s;subset=[]
                while t:
                    if t.bit_count() in (4,5,6):subset.append(t)
                    t=(t-1)&s
                rad[v,s]=[ids['radial',u,v^(1<<i)] for u in subset for i in range(8) if u>>i&1]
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
            if tag in W5:val=W5[tag][t-2]
            elif tag.startswith('6z'):val=W6[tag[2:]][t-3]
            if val:terms[ir]+=val
        if radial:terms.update(rad[v,s])
        if neighbor:
            for i in range(8):
                if not s>>i&1:continue
                y=v^(1<<i)
                for u in [255]+[255^(1<<a) for a in range(8) if a!=i]:
                    q=(u&s).bit_count()
                    for b in range(1,5):
                        terms[ids['near'+str(b),u,y]]+=q-1-b
        for i,w in terms.items():
            ix.append(i);jx.append(j);ws.append(w)
    from boards446 import board_map
    represented=set();nb=0
    for board in boards:
        if board in represented:continue
        represented.update(board_map(board,pi) for pi in actions)
        j=len(cols)+nb;nb+=1
        terms=Counter({ids['mix',0,0]:1})
        for (i,k,s,t),num in marks(board).items():
            u=255^(1<<i|1<<k);a=s<<i|t<<k
            terms[ids['stars',u,a]]+=3*num
            terms[ids['full',u,a]]-=2*num
            roots_here=sum(x&~u==a for x in roots)
            for suffix,weight in W6.items():terms[ids['6z'+suffix,u,a]]+=cap6(roots_here,0,weight)-cap6(roots_here,num,weight)
        for ir,w in terms.items():ix.append(ir);jx.append(j);ws.append(w)
    A=coo_matrix((ws,(ix,jx)),shape=(len(labels),len(cols)+nb)).tocsr()
    eq=np.array(eq);rhs=np.array(rhs)
    Z=hstack((A[eq],np.zeros((sum(eq),1))))
    N=hstack((A[~eq],-np.ones((sum(~eq),1))))
    st=time.process_time()
    ans=linprog([0]*(len(cols)+nb)+[1],A_ub=N,b_ub=rhs[~eq],A_eq=Z,b_eq=rhs[eq],bounds=(0,None),method='highs-ipm',options={'threads':1,'time_limit':2.6})
    print(key,A.shape,'status',ans.status,ans.fun,'cpu',time.process_time()-st,flush=True)
    if not ans.success or ans.fun<1e-8:return
    y=np.empty(len(rhs));y[eq]=ans.eqlin.marginals;y[~eq]=ans.ineqlin.marginals
    for den in (5,10,32,100,300,1000,10000,100000,1000000):
        w=np.rint(y*den).astype(np.int64);w[~eq]=np.minimum(w[~eq],0)
        lhs=np.asarray(w@A).ravel()
        for i in set(verts):
            w[i]-=max(p for p,j in zip(lhs,verts) if i==j)
        w[ids['mix',0,0]]-=max((w@A)[len(cols):])
        if max(w@A)<=0 and w@rhs>0:
            result=dict(index=key,incidences=ell,demands=m,gap=int(w@rhs),prices=[])
            for (tag,u,a),i in sorted(ids.items()):
                if tag not in ('vertex','mix') and w[i]:result['prices'].append([tag,u,a,int(w[i])])
            (D/f'price-{key:02}.json').write_text(json.dumps(result,separators=(',',':'))+'\n');break

if __name__=='__main__':
    from boards446 import group
    start=time.process_time()
    for j,(l,m,b) in enumerate(group()):
        if j==9:continue
        if not [x for x in sys.argv[1:] if x.isdigit()] or str(j) in sys.argv[1:]:
            get((j,l,m,b))
    print('whole program CPU after importing SciPy',time.process_time()-start,flush=True)
