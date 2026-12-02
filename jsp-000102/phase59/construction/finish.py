"""Reuse exact square-price inequalities across the five difficult fixed layers."""
from price import (D,E,F,HERE,Q,all_squares,edge_list,inputs,graph,verify_graph,
                   coo_matrix,linprog,np,combinations,gzip,json,time,resource,os)
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csr_matrix,eye,hstack
import sys

os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
pos={e:i for i,e in enumerate(E)}
inc=coo_matrix((np.ones(4*len(Q)),(np.repeat(np.arange(len(Q)),4),F.ravel())),shape=(len(Q),len(E))).tocsr()
neg=hstack((-inc.T,-eye(len(E),format='csr')),format='csr')


def shore_options(R):
    outside=np.array(sorted(set(range(128))-R))
    people=np.array(sorted(R))
    pairs=np.array(list(combinations(outside,2)))
    def shore(i):
        if i<len(outside):return R|{int(outside[i])}
        v,g=divmod(i-len(outside),len(pairs))
        return (R-{int(people[v])})|set(map(int,pairs[g]))
    return people,outside,pairs,shore


def packed(y):
    qslack=np.full(len(E),D,dtype=np.int64)
    for i,z in y:qslack[F[i]]-=z
    return np.maximum(qslack,0)


def bounds(fixed,params,y):
    ins,out,p,where=params
    s=packed(y)
    w=np.zeros((128,128),dtype=np.int64)
    for x,z in fixed:
        w[x,z]=w[z,x]=s[pos[x,z]]
    inc0=w[:,ins].sum(axis=1)
    base=3*sum(z for i,z in y)+int(s.sum())-int(inc0[ins].sum())//2
    c=base+inc0[ins,None]-inc0[p[:,0]]-inc0[p[:,1]]+w[np.ix_(ins,p[:,0])]+w[np.ix_(ins,p[:,1])]-w[p[:,0],p[:,1]]
    return np.r_[base-inc0[out],c.ravel()]


def optimize_fixed(fixed,C):
    allow=np.array([int(e not in fixed or not set(e)<=C) for e in E])
    res=linprog(np.r_[np.full(len(Q),3.),allow],A_ub=neg,b_ub=-np.ones(len(E)),bounds=(0,None),method='highs')
    assert res.success
    y=[[i,int(round(D*v))] for i,v in enumerate(res.x[:len(Q)]) if round(D*v)>0]
    return allow,y


def heuristic(allow):
    ans=milp(-np.ones(len(E)),integrality=np.ones(len(E)),bounds=Bounds(0,allow),
             constraints=LinearConstraint(inc,0,3),options={'time_limit':0.5,'mip_rel_gap':0})
    if ans.x is None:return None
    return {e for e,u in zip(E,ans.x) if u>0.5}


def main():
    start=time.monotonic()
    src=json.loads(gzip.decompress((HERE/'prices.json.gz').read_bytes()))['checked']
    rows=[]
    best=set(tuple(map(int,l.split())) for l in (HERE/'winner.edges').read_bytes().splitlines())
    best_key=None
    probes=0
    for cost in src['prices']:
        if max(min(s,t) for s,t in zip(cost['bounds'][:2],cost['refined012'][:2]))<299:continue
        side,index=cost['side'],cost['index']
        fixed,partner,R=inputs(side,index);params=shore_options(R);where=params[3]
        v=bounds(fixed,params,cost['prices'])
        initial=int(np.count_nonzero(v>=299*D))
        marks=set();reduced=[];results=[]
        for it in range(48):
            available=np.flatnonzero(v>=299*D)
            available=[int(k) for k in available if int(k) not in marks]
            if not available:break
            k=max(available,key=lambda j:v[j])
            C=where(k)
            allow,y=optimize_fixed(fixed,C)
            bonus=bounds(fixed,params,y)
            np.minimum(v,bonus,out=v)
            reduced.append([k,y])
            if int(v[k])>=299*D:marks.add(k)
            if (int(v[k])>=297*D and probes<12) or (not results and probes<15):
                probes+=1
                free=heuristic(allow)
                if free is not None:
                    z=graph(fixed,free,C,side)
                    assert len(z)==len(free)+384 and verify_graph(z)[4]==0
                    results.append([k,len(z)])
                    if len(z)>len(best):best=z;best_key=[side,index,k,sorted(C)]
                    if len(z)>=683:
                        print("FOUND!",len(z),flush=True);break
        pending=np.flatnonzero(v>=299*D).tolist()
        print(side,index,initial,'->',len(pending),'cuts',len(reduced),'best',max((z for k,z in results),default=0),flush=True)
        rows.append(dict(side=side,index=index,initial=initial,certificates=reduced,open=pending,attainments=results))
        if len(best)>=683:break
    if best_key:
        (HERE/'optimized.edges').write_text(''.join(f'{a} {b}\n' for a,b in sorted(best)))
    result=dict(checked=dict(rows=rows,winner=best_key,best=len(best)),cpu=time.process_time(),wall=time.monotonic()-start,peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    (HERE/'refinement.json.gz').write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
    print(result['cpu'],result['wall'],result['peak_KiB'],len(best),flush=True)
if __name__=='__main__':main()
