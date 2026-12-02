"""Try new free facets on the closest legal connector sets; only physical witnesses are claimed."""
from finish import *
from scipy.sparse import vstack
from collections import Counter

def run():
    start=time.monotonic()
    src=json.loads(gzip.decompress((HERE/'prices.json.gz').read_bytes()))['checked']
    best={tuple(map(int,l.split())) for l in (HERE/'winner.edges').read_bytes().splitlines()}
    rng=np.random.default_rng(59085)
    candidates=[]
    for side,index,size in src['attained_by_index']:
        if size<679:continue
        fixed,free,R=inputs(side,index);par=shore_options(R)
        inside,outside,p,where=par
        w=np.zeros((128,128),dtype=np.int64)
        for x,y in fixed&free:w[x,y]=w[y,x]=1
        d=w[:,inside].sum(axis=1);base=int(d[inside].sum())//2
        c=base-d[inside,None]+d[p[:,0]]+d[p[:,1]]-w[np.ix_(inside,p[:,0])]-w[np.ix_(inside,p[:,1])]+w[p[:,0],p[:,1]]
        counts=np.r_[base+d[outside],c.ravel()]
        for k in rng.permutation(np.flatnonzero(counts==counts.min()))[:10]:
            candidates.append((side,index,int(k)))
    order=rng.permutation(len(candidates)).tolist()
    examined=[];source=None
    for t in order:
        side,index,k=candidates[t]
        fixed,free,R=inputs(side,index);C=shore_options(R)[3](k)
        allow=np.array([not(e in fixed and e[0] in C and e[1] in C) for e in E])
        old=np.array([e in free and allow[j] for j,e in enumerate(E)])
        # Fractional upper search, with a secondary preference for the original graph.
        objective=-(1+0.0015*old+0.0007*rng.random(len(E)))
        lp=linprog(objective,A_ub=inc,b_ub=np.full(len(Q),3),bounds=list(zip(np.zeros(len(E)),allow.astype(int))),method='highs')
        assert lp.success
        # Keep all shared 0/1 decisions of the LP and starting graph on this trial.
        lb=old & (lp.x>0.99999)
        ub=allow & (old | (lp.x>0.00001))
        ans=milp(objective,integrality=np.ones(len(E)),bounds=Bounds(lb,ub),constraints=LinearConstraint(inc,0,3),
                 options={'time_limit':0.15,'mip_rel_gap':0})
        if ans.x is None:
            examined.append([side,index,k,None]);continue
        upper={e for u,e in zip(ans.x,E) if u>0.5}
        G=graph(fixed,upper,C,side);assert len(G)==384+len(upper) and verify_graph(G)[4]==0
        examined.append([side,index,k,len(G)])
        if len(G)>len(best):
            best=G;source=[side,index,k,sorted(C)]
        if len(G)>=683:break
    dest=HERE/'attained.edges'
    dest.write_text("".join(f"{x} {y}\n" for x,y in sorted(best)))
    res={"checked":{"best":len(best),"where":source,"trials":examined},"cpu":time.process_time(),
         "wall":time.monotonic()-start,"peak_KiB":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    (HERE/'attained.json').write_text(json.dumps(res,indent=1)+'\n')
    print(len(best),str(source)[:55],dict(Counter(v[-1] for v in examined)),res["cpu"],res["wall"],res["peak_KiB"])
if __name__=='__main__':run()
