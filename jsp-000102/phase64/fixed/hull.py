"""Price the joint four-cell optimal occupancy vectors in actual period-averaged graph slots."""
from tables import *
from itertools import combinations
import argparse
def setup(i,t):
    _,_,_,m,cuts=rows()[i];axes,masks,_=cuts[0];es,fs=raw.geometry();num={e:j for j,e in enumerate(es)}
    periods=[0,15,113,126]
    key=lambda j:min(num[tuple(sorted((es[j][0]^s,es[j][1]^s)))] for s in periods)
    keys=sorted({key(j) for j in range(448)});index={k:i for i,k in enumerate(keys)}
    conv=[index[key(j)] for j in range(448)];upper=[4*(1+int(bool((1<<es[k][0]|1<<es[k][1])&m))) for k in keys]
    ineq=[];seen=set()
    def add(ids,b,sign=1):
        c=Counter(conv[j] for j in ids)
        rec=(tuple(sorted((j,v*sign) for j,v in c.items())),b*sign)
        if rec not in seen:ineq.append(rec);seen.add(rec)
    for k in range(7):
        for s in [-1,1]:add(list(range(k*64,k*64+64)),340,s)
    for ax,cells in raw.faces():
        for verts,ids in cells:
            h=sum((m>>x&1)<<j for j,x in enumerate(verts));add(ids,4*raw.capacities()[len(ax)][h])
    for n,b,c in [(5,112,100),(6,264,240)]:
        for a in combinations(range(7),n):
            rem=127^sum(1<<k for k in a)
            for x in range(128):
                if x&~rem:continue
                ids=[j for j,(v,w) in enumerate(es) if v&rem==x and w&rem==x]
                holes=sum(m>>u&1 for u in range(128) if u&rem==x)
                add(ids,4*min(b,c+holes))
    cells=[];used=set()
    for (slots,pats),(points,_),h in zip(physical_patterns(t,axes,masks),dict(raw.faces())[axes],masks):
        rep=min((points[0]^s)&(127^sum(1<<k for k in axes)) for s in periods)
        if rep in used:continue
        used.add(rep);cells.append((h,[conv[j] for j in slots],pats))
    return ineq,upper,cells
def cert(i,t,proof):
    ineq,upper,cells=setup(i,t);cf=Counter();rhs=0
    for j,w in proof["rows"]:
        assert w>0
        terms,b=ineq[j];rhs+=w*b
        for k,c in terms:cf[k]+=w*c
    for (_,ids,pats),ps in zip(cells,proof["cells"],strict=True):
        assert len(ps)==32
        vals=[sum(p*(((lo>>a)&1)+((hi>>a)&1)) for a,p in enumerate(ps) if p) for lo,hi in pats]
        rhs+=4*max(vals)
        for k,c in zip(ids,ps):cf[k]+=c
    return sum(min(0,cf[j]*u) for j,u in enumerate(upper))-rhs
def search(i,t):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    ineq,upper,cells=setup(i,t);N=len(upper);x0=N+1;u=[];ub=[];a=[];b=[];sp=[]
    for j,(row,bound) in enumerate(ineq):
        for k,v in row:u.append((j,k,v))
        u.append((j,N,-1));ub.append(bound)
    for _,ids,pats in cells:
        for j in range(len(pats)):a.append((len(b),x0+j,1))
        b.append(1);start=len(b)
        for k,x in enumerate(ids):a.append((start+k,x,1));b.append(0)
        for j,(lo,hi) in enumerate(pats):
            for bit in range(32):
                v=(lo>>bit&1)+(hi>>bit&1)
                if v:a.append((start+bit,x0+j,-4*v))
        x0+=len(pats);sp.append(start)
    def matrix(z,m):
        r,c,v=zip(*z);return coo_matrix((v,(r,c)),shape=(m,x0)).tocsr()
    obj=np.zeros(x0);obj[N]=1
    r=linprog(obj,A_ub=matrix(u,len(ub)),b_ub=ub,A_eq=matrix(a,len(b)),b_eq=b,
        bounds=[(0,x) for x in upper]+[(0,None)]*(x0-N),method="highs")
    assert r.success
    if r.fun<=1e-8:return {"floating_optimum":r.fun}
    for scale in (1,2,4,8,16,32,64,256,1024,10000,1000000):
        p=dict(rows=[[j,round(-v*scale)] for j,v in enumerate(r.ineqlin.marginals) if round(-v*scale)>0],
               cells=[[round(-v*scale) for v in r.eqlin.marginals[s:s+32]] for s in sp])
        gap=cert(i,t,p)
        if gap>0:return dict(gap=gap,certificate=p,floating_optimum=r.fun)
    raise ValueError(r.fun)
if __name__=="__main__":
    from solve import first,cert as costs
    p=argparse.ArgumentParser();p.add_argument("--discover",action="store_true");p.add_argument("--record",action="store_true")
    opts=p.parse_args();start=costs.cpu();t=first("lp");f=d/"lp.json"
    if opts.discover:
        got={}
        for i in [35,20,6,12,14,19,24,36]:
            got[i]=search(i,t);print(i,got[i].get("gap"),got[i]["floating_optimum"],flush=True)
        if opts.record:f.write_text(json.dumps(dict(rows=got,cpu_s=round(costs.cpu()-start,4)),indent=1)+"\n")
    else:
        for i,r in json.loads(f.read_bytes())["rows"].items():
            if "gap" in r:assert cert(int(i),t,r["certificate"])==r["gap"]>0
