"""Exact infeasibility certificates shared between the 98 possible signed-axis changes."""
from pathlib import Path
import json,sys,argparse,time
from functools import lru_cache
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parents[1]/'phase65/construction'))
from prices import matrix
role,slots,rows,old=matrix(); wh={e:i for i,e in enumerate(slots)}
def rhs(s,h,d):return [old[i]-85-3*(i==h)+s*(i==d) for i in range(7)]
def vectors(doc):
    L,mu=doc;assert len(mu)==7 and all(0<=j<len(rows) and a>0 for j,a in L)
    co=[-mu[e//64]*(1 if role[e]==2 else -1) for e in slots]
    for j,a in L:
        z,ds=rows[j];co[wh[z]]-=a
        for e in ds:co[wh[e]]+=a
    return co,mu
def bounds(v,b,p):
    co,mu=v
    return sum(a*c for a,c in zip(mu,b))+sum(max(x,0) for x in co)+sum(co[i]*k-max(co[i],0) for i,k in p.items())
def verify(data):
    dual=[vectors(r) for r in data['dual']]
    def walk(node,b,p):
        if isinstance(node,int):
            assert 0<=node<len(dual) and bounds(dual[node],b,p)<0
            return 1
        i,a,z=node;assert i in range(len(slots)) and i not in p
        return walk(a,b,{**p,i:0})+walk(z,b,{**p,i:1})
    counts={}
    for s,h,d,tree in data['charts']:
        assert (s,h,d) not in counts
        counts[s,h,d]=walk(tree,rhs(s,h,d),{})
    return counts

def discover(budget):
    import numpy as np
    import scipy.optimize as opt
    n,m=len(slots),len(rows);A=np.zeros((m,n));E=np.zeros((7,n))
    for j,(z,ds) in enumerate(rows):
        A[j,wh[z]]=1
        for e in ds:A[j,wh[e]]=-1
    for i,e in enumerate(slots):E[e//64,i]=1 if role[e]==2 else -1
    SA=np.hstack([A,np.zeros((m,14)),-np.eye(m)])
    SE=np.hstack([E,np.eye(7),-np.eye(7),np.zeros((7,m))])
    obj=[0]*n+[1]*(m+14)
    pool=[];bank=[];charts=[];skipped=[];global_time=time.process_time()
    for s in [-1,1]:
      for h in [0,2,3,5,6,4,1]:
       for d in range(7):
        b=rhs(s,h,d)
        deadline=min(global_time+budget,time.process_time()+0.60)
        base=[sum(x*y for x,y in zip(mu,b))+sum(max(z,0) for z in co) for co,mu in bank]
        def walk(pin):
            if time.process_time()>deadline:raise TimeoutError
            for j,B in enumerate(base):
                co=bank[j][0]
                if B+sum(co[i]*k-max(0,co[i]) for i,k in pin.items())<0:return j
            box=[(pin[i],pin[i]) if i in pin else (0,1) for i in range(n)]+[(0,None)]*(m+14)
            r=opt.linprog(obj,SA,np.zeros(m),SE,b,bounds=box)
            assert r.success
            if r.fun>1e-7:
                scale=1<<19;lam=[int(round(-x*scale)) for x in r.ineqlin.marginals];mu=[int(round(-x*scale)) for x in r.eqlin.marginals]
                doc=[[(i,v) for i,v in enumerate(lam) if v],mu];v=vectors(doc);assert bounds(v,b,pin)<0
                pool.append(doc);bank.append(v);base.append(sum(x*y for x,y in zip(mu,b))+sum(max(z,0) for z in v[0]));return len(pool)-1
            cs=[(min(x,1-x),role[e]==0,i) for i,(x,e) in enumerate(zip(r.x,slots)) if 1e-7<x<1-1e-7]
            if not cs:raise ValueError('integer')
            i=max(cs)[2];return [i,walk({**pin,i:0}),walk({**pin,i:1})]
        try:tree=walk({});charts.append([s,h,d,tree])
        except (TimeoutError,ValueError) as e:skipped.append([s,h,d,type(e).__name__])
      print(s,'closed',len(charts),'skipped',len(skipped),'cpu',time.process_time()-global_time,flush=True)
    return dict(charts=charts,dual=pool,open=skipped,cpu=time.process_time()-global_time)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--fit',type=float);args=ap.parse_args();path=D/'exception.json'
    if args.fit:
        z=discover(args.fit);verify(z);path.write_text(json.dumps(z,separators=(',',':'))+'\n')
    z=json.loads(path.read_text());t=verify(z);print('closed',len(t),'leaves',sum(t.values()),'open',z['open'])
