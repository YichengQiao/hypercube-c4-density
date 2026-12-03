"""A binary split tree with exact, box-aware Farkas leaves. Plain Python checks it."""
from prices import matrix, D
import sys, json, argparse, time, resource

def leaf(h, assignments, doc, lower=0):
    role,slots,rows,old=matrix(); lam=doc['row']; mu=doc['axes']
    assert len(lam)==len(rows) and len(mu)==7 and min(lam)>=0
    cost=[0]*448
    for (z,ds),v in zip(rows,lam):
        cost[z]+=v
        for e in ds:cost[e]-=v
    extra=doc.get('atleast',0);assert extra>=0
    total=sum(u*(old[d]-85-3*(h==d)) for d,u in enumerate(mu))-lower*extra
    for e in slots:
        c=-cost[e]-mu[e//64]*(1 if role[e]==2 else -1)+extra*(role[e]==0)
        total+=c*assignments[e] if e in assignments else max(0,c)
    assert total<0 and total==doc['bound']

def verify(h, node, pins, lower=0):
    if isinstance(node,dict):
        leaf(h,pins,node,lower);return 1,0
    e,a,b=node;role,_,_,_=matrix();assert e not in pins and role[e]!=1
    a0,d0=verify(h,a,{**pins,e:0},lower);a1,d1=verify(h,b,{**pins,e:1},lower)
    return a0+a1,1+max(d0,d1)

def build(h=4,lower=0):
    import numpy as np
    from scipy.optimize import linprog
    role,slots,rows,old=matrix();L=len(slots);n=len(rows)+bool(lower);where={e:i for i,e in enumerate(slots)}
    A=np.zeros((n,L));E=np.zeros((7,L));c=[0]*L+[1]*(14+n)
    for i,(z,others) in enumerate(rows):
        A[i,where[z]]=1
        for e in others:A[i,where[e]]=-1
    for i,e in enumerate(slots):E[e//64,i]=1 if role[e]==2 else -1
    arhs=np.zeros(n)
    if lower:
        A[-1]=[-int(role[e]==0) for e in slots];arhs[-1]=-lower
    # Error variables make the LP feasible for every branch. A strictly
    # positive optimal error gives a separating combination of actual rows.
    softA=np.hstack([A,np.zeros((n,14)),-np.eye(n)])
    softE=np.hstack([E,np.eye(7),-np.eye(7),np.zeros((7,n))])
    rhs=[old[d]-85-3*(d==h) for d in range(7)]
    nodes=0;deadline=time.process_time()+13
    def rec(pins):
        nonlocal nodes
        nodes+=1
        if nodes>1600 or time.process_time()>deadline:raise TimeoutError(nodes)
        bounds=[(pins[e],pins[e]) if e in pins else (0,1) for e in slots]+[(0,None)]*(n+14)
        r=linprog(c,softA,arhs,softE,rhs,bounds=bounds)
        assert r.success
        if r.fun>1e-6:
            scale=1<<20
            lam=[int(round(-k*scale)) for k in r.ineqlin.marginals]
            mu=[int(round(-k*scale)) for k in r.eqlin.marginals]
            coeff=-np.array(lam,dtype=np.int64)@A.astype(np.int64)-np.array(mu,dtype=np.int64)@E.astype(np.int64)
            bound=int(np.dot(rhs,mu)+np.dot(arhs,lam))+sum(int(a)*pins[e] if e in pins else max(0,int(a)) for e,a in zip(slots,coeff))
            out=dict(row=lam[:len(rows)],axes=mu,bound=bound)
            if lower:out['atleast']=lam[-1]
            leaf(h,pins,out,lower);return out
        # Branch on a fractional 0/1 edit. Prefer a promoted slot when tied.
        choices=[(min(x,1-x),int(not role[e]),e) for e,x in zip(slots,r.x) if 1e-6<x<1-1e-6]
        assert choices,'integer positive model'
        e=max(choices)[2]
        return [e,rec({**pins,e:0}),rec({**pins,e:1})]
    return rec({})

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--fit',action='store_true');ap.add_argument('--lower',type=int,default=0);a=ap.parse_args()
    lo=a.lower;path=D/(f'branch-old-{lo}.json' if lo else 'branch-price.json');h=1 if lo else 4
    if a.fit:
        begin=time.process_time();tree=build(h,lo);data=dict(h=h,tree=tree,leaves_depth=verify(h,tree,{},lo),cpu=time.process_time()-begin)
        path.write_text(json.dumps(data,separators=(',',':'))+'\n')
    saved=json.loads(path.read_text());assert saved['h']==h
    result=verify(h,saved['tree'],{},lo);assert list(result)==saved['leaves_depth'];print('heavy',h,'minimum promotions',lo,result)
