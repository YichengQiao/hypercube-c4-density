"""Orbit-averaged LP in the one-shore star indicators; search only, certificates checked separately."""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from math import comb,gcd
from functools import lru_cache
from pathlib import Path
import sys,time,argparse,json,os
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'phase9/upper/.deps'))
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
def actions(roots,mark):
    sigs=set(roots)
    out=[]
    for perm in permutations(range(8)):
        def p(x):return sum(1<<perm[i] for i in range(8) if x>>i&1)
        a,b=p(roots[1]),p(roots[2])
        for t in roots:
            if {t,a^t,b^t}!=sigs:continue
            if mark and (p(mark[0])^t!=mark[0] or p(mark[1])!=mark[1]):continue
            out.append((t,[p(x) for x in range(256)]))
    return out
def q6cap(k,l,c):
    return max(s for s in range(161) if 4*s+2*c<=632+5*l and (s+l-32-c)%3==0)
def planes(k,has4):
    pts=[(l,c,q6cap(k,l,c)) for l in range(1+has4) for c in range(k,5)]
    # Bound S, or S with a tilt on c and L; deduplicate domination on integer endpoints.
    coll={}
    for a in range(1,5):
      for b in range(-5,6):
       for u in range(-6 if has4 else 0,7 if has4 else 1):
        if gcd(gcd(a,abs(b)),abs(u))!=1:continue
        z=max(a*s+b*c+u*l for l,c,s in pts)
        ties=[(l,c) for l,c,s in pts if a*s+b*c+u*l==z]
        if (not has4 and len(set(c for l,c in ties))>=2) or (has4 and len(ties)>=3 and
           any((y[0]-x[0])*(w[1]-x[1])!=(y[1]-x[1])*(w[0]-x[0]) for x,y,w in combinations(ties,3))):
            coll[a,b,u,z]=None
    return list(coll)
def budget(k,l,u,R):
    pairs=[(h,q6cap(k,l,k+h)-3*w) for h in range(5-k) for w in range(R+1-(h+1-u)//2)]
    rules=[]
    for z,b in [(0,1),(0,-1)]+[(z,b) for z in (-1,1) for b in range(-4,5)]:
        cap=max(z*s+b*h for h,s in pairs);wins=[h for h,s in pairs if z*s+b*h==cap]
        if z and len(pairs)>1 and len(set(wins))==1 and min(h for h,s in pairs)!=max(h for h,s in pairs):continue
        rules.append((z,b,cap))
    return rules
def model(roots,mark=None,fours=1,median=False,badcap=False,cliques=False,tight=False,heavy=None,common=None):
    center=(3,213) if median else None
    group=actions(roots,mark)
    if center:group=[(s,t) for s,t in group if t[center[0]]^s==center[0] and t[center[1]]==center[1]]
    if heavy is not None:group=[(s,t) for s,t in group if t[1<<heavy]==1<<heavy]
    verts=[x for x in range(256) if not x.bit_count()%2]
    degs={8:3,6:34+fours,5:91-2*fours,4:fours}
    # Classify labelled vertices/cells. Cell represented by free axes and address outside them.
    bycell={};classes=[]
    for n in (0,2,3,6):
      for D in range(256):
       if D.bit_count()!=n:continue
       for x in (verts if n==0 else range(256)):
        if x&D or (D,x) in bycell:continue
        images={(p[D],(p[x]^t)&~p[D]) for t,p in group}
        j=len(classes);classes.append((D,x,len(images)));bycell.update({y:j for y in images})
    rows=[];rowids={};eq=[];lim=[];cols=[];ci=[];rr=[];cc=[];vv=[]
    def row(label,b,is_eq=False):
        j=len(rows);rows.append(label);eq.append(is_eq);lim.append(b);rowids[tuple(label)]=j;return j
    plane={k:planes(k,fours) for k in range(4)}
    rules={}
    R=(sum(int(sum((r&q)==(mark[0]&q) for r in roots)%2) for q in range(256)
             if q.bit_count()==2 and (q&mark[1])==q)-5) if tight else None
    for i,(D,x,size) in enumerate(classes):
        n=D.bit_count();key=[n,D,x]
        if n==0:row(key,size,True)
        if n in (2,3):row(key,size)
        if n==6:
           k=sum((r&~D)==x for r in roots)
           for a,b,u,cap in plane[k]:row(key+[a,b,u],size*cap)
           if tight:
               l=int((mark[0]&~D)==x and (mark[1]&D).bit_count()==2)
               rules[D,x]=budget(k,l,(k%2)^l,R)
               for z,b,cap in rules[D,x]:row([12,D,x,z,b],size*cap)
    for d,val in degs.items():row([9,d],val,True)
    if badcap:
        O=sum(sum((r&q)==v for r in roots)%2 for q in range(256) if q.bit_count()==2 for v in range(256) if v&~q==0)
        row([10,0],2 if fours else 72-O)
    if common is not None:row([14,192],-common)
    ax={}
    if heavy is not None:
        for i in range(8):
            if i in ax:continue
            inds={(p[1<<i]).bit_length()-1 for t,p in group}
            ri=row([13,i],sum(88 if j==heavy else 85 for j in inds),True);ax.update(dict.fromkeys(inds,ri))
    radial={}
    if cliques:
      for D in range(256):
        if D.bit_count() not in (4,5,6):continue
        for y in range(256):
          if y.bit_count()%2==0 or (D,y) in radial:continue
          images={(p[D],p[y]^t) for t,p in group}
          ri=row([11,D,y],len(images));radial.update({z:ri for z in images})
    seen=set()
    for x in verts:
      for m in range(256):
        d=m.bit_count()
        if d not in degs or degs[d]==0 or ((x in roots)!=(d==8)):continue
        if mark and ((x==mark[0])!=(d==4) or (x==mark[0] and m!=mark[1])):continue
        if center and ((x==center[0] and m!=center[1]) or ((x^center[0]).bit_count()==2 and m&center[1]&(x^center[0])==(x^center[0]))):continue
        if (x,m) in seen:continue
        if any((x^r).bit_count()==2 and m&(x^r)==(x^r) for r in roots):continue
        if mark and (x^mark[0]).bit_count()==2 and m&mark[1]&(x^mark[0])==(x^mark[0]):continue
        imgs={(p[x]^t,p[m]) for t,p in group};seen.update(imgs)
        j=len(cols);cols.append((x,m,len(imgs)));a=Counter()
        def index(D):return classes[bycell[D,x&~D]]
        D0,x0,nz=index(0);a[rowids[0,D0,x0]]=1
        a[rowids[9,d]]=1
        if common is not None:a[rowids[14,192]]=-(m&192).bit_count()
        if heavy is not None:
            for haxis in range(8):
                if m>>haxis&1:a[ax[haxis]]+=1
        if badcap and d==6:
            omitted=255^m
            if sum((r&omitted)==(x&omitted) for r in roots)%2==0:a[rowids[10,0]]=1
        for D in range(1,256):
          nd=D.bit_count()
          if cliques and nd in (4,5,6) and m&D==D:
            for j0 in range(8):
              if D>>j0&1:a[radial[D,x^1<<j0]]+=1
          if nd in (2,3):
            if m&D==D:
              dr,xr,nr=index(D);a[rowids[nd,dr,xr]]+=1
          if nd==6:
            dr,xr,nr=index(D);k=sum((r&~dr)==xr for r in roots);local=(m&D).bit_count()
            for z,b,u,cap in plane[k]:a[rowids[6,dr,xr,z,b,u]]+=z*comb(local,3)+b*(local==6)+u*(local<=2)
            if tight:
                for z,b,cap in rules[dr,xr]:a[rowids[12,dr,xr,z,b]]+=z*comb(local,3)+b*int(d==6 and local==6)
        for i,t in a.items():
          if t:rr.append(i);cc.append(j);vv.append(t)
    A=csr_matrix((vv,(rr,cc)),shape=(len(rows),len(cols)));eq=np.array(eq);b=np.array(lim)
    return A,b,eq,rows,cols
def solve(roots,mark,fours,store=None,median=False,badcap=False,limit=4,cliques=False,tight=False,heavy=None,common=None):
    st=time.process_time();A,b,eq,labels,cols=model(roots,mark,fours,median,badcap,cliques,tight,heavy,common)
    # Minimize common unit of infeasibility on all one-sided restrictions. Equalities are exact.
    from scipy.sparse import hstack
    Au=hstack((A[~eq],-np.ones(((~eq).sum(),1))));Ae=hstack((A[eq],np.zeros((eq.sum(),1))))
    res=linprog([0]*len(cols)+[1],A_ub=Au,b_ub=b[~eq],A_eq=Ae,b_eq=b[eq],bounds=(0,None),
                method='highs-ipm',options={'time_limit':limit,'threads':1})
    if not res.success:print('limit',mark,res.status,round(time.process_time()-st,3),flush=True);return
    print(roots,mark,fours,A.shape,res.fun,round(time.process_time()-st,3),flush=True)
    if res.fun>1e-8:
        price=np.zeros(len(labels));price[eq]=res.eqlin.marginals;price[~eq]=res.ineqlin.marginals
        # Sum exact row multipliers; absorb residuals by each physical vertex's best possible star.
        for den in [60,120,1000,10000,100000,1000000]:
            w=np.rint(price*den).astype(np.int64);assert np.all(w[~eq]<=0)
            co=np.asarray(w@A).ravel();delta=int(w@b)
            by=defaultdict(list)
            AA=A.tocsc()
            for j,(x,m,n) in enumerate(cols):
                ir=next(i for i in AA.indices[AA.indptr[j]:AA.indptr[j+1]] if labels[i][0]==0);by[ir].append(co[j])
            for i,z in by.items():
                v=max(z);w[i]-=v
            if np.max(w@A)<=0 and w@b>0:
                out=dict(roots=roots,mark=mark,fours=fours,median=median,badcap=badcap,heavy=heavy,common=common,prices=[[labels[i],int(v)] for i,v in enumerate(w) if v],gap=int(w@b))
                if store:(HERE/store).write_text(json.dumps(out,separators=(',',':'))+'\n')
                return
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--roots',default='0,15,51');a.add_argument('--fours',type=int,default=1);a.add_argument('--mark');a.add_argument('--save')
    a.add_argument('--center',action='store_true');a.add_argument('--bad',action='store_true');a.add_argument('--limit',type=int,default=4);a.add_argument('--cliques',action='store_true')
    kw=a.parse_args();solve(tuple(map(int,kw.roots.split(','))),tuple(map(int,kw.mark.split(','))) if kw.mark else None,kw.fours,kw.save,kw.center,kw.bad,kw.limit,kw.cliques)
