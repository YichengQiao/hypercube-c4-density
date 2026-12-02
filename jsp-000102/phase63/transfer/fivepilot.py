"""Bounded local Q5 two-layer search with a ten-position prescribed hole set."""
import itertools,gzip,json,sys,time
from functools import lru_cache
from local import geom,model,HERE
if sys.platform=="win32":sys.path.insert(0,str(HERE.parents[2]/"proof/.deps"))
from pysat.solvers import Glucose4
def placements(m):
    res={}
    for ds in itertools.combinations(range(7),5):
        xs=[sum((z>>i&1)<<k for i,k in enumerate(ds)) for z in range(32)]
        h=sum((m>>v&1)<<i for i,v in enumerate(xs))
        if h in res:continue
        orb=set()
        for p in itertools.permutations(range(5)):
            ys=[sum(((x>>i)&1)<<k for i,k in enumerate(p)) for x in range(32) if h>>x&1]
            for t in range(32):orb.add(sum(1<<(y^t) for y in ys))
        tag=min(orb);res.update({q:tag for q in orb})
    return sorted(set(res.values()))
def test():
    data=json.loads(gzip.decompress((HERE/"periods.json.gz").read_bytes()))["charts"];m=int(data[2613][0],16)
    reps=placements(m);print("reps",len(reps),reps,flush=True);start=time.process_time()
    for mask in reps:
        for target in (107,):
            c=model(5,mask,target,[(list(range(1,161)),target),(list(range(1,81)),54)])
            with Glucose4(bootstrap_with=c) as s:
                s.conf_budget(5000);ans=s.solve_limited()
                print(mask,target,ans,s.accum_stats()["conflicts"],round(time.process_time()-start,3),flush=True)
if __name__=="__main__":test()
