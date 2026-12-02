"""Find a four-edit mask that survives the projection relaxation."""
import argparse
from itertools import combinations, permutations
from time import process_time
from projection import *
from scipy.optimize import Bounds, LinearConstraint, milp

def permute(x,p):
    return sum((x>>k&1)<<p[k] for k in range(7))
def placements(one):
    fam=(15,) if one else ()
    cells=[x for x in W if r[x]<4 or x in fam]
    group=[p for p in permutations(range(7)) if not one or permute(15,p)==15]
    images=[{x:permute(x,p) for x in cells} for p in group]
    seen=set()
    need=(207-6*len(fam))-147
    for es in combinations(cells,4):
        if sum(A[r[x]] for x in es)<need or es in seen:continue
        seen.update(tuple(sorted(u[x] for x in es)) for u in images)
        yield es

def main(seconds):
    start=process_time()
    total=0
    for one in (False,True):
        f=(15,) if one else ()
        for e in placements(one):
            mat,rhs,bds=data(f,4,e,envelope=True)
            lp=linprog(np.zeros(len(bds)),A_ub=mat,b_ub=rhs,bounds=bds,method="highs")
            total+=1
            if lp.status==2:continue
            assert lp.success
            n=len(bds)
            sol=milp(np.zeros(n),constraints=LinearConstraint(mat,-np.inf,rhs),
                     bounds=Bounds(*zip(*bds)),integrality=[1]*35+[0]*(n-35),
                     options={"time_limit":seconds})
            print("case",f,e,"continuous survives","integer status",sol.status,"tests",total,"cpu",round(process_time()-start,3),flush=True)
            if sol.x is not None:
                ts=[x for x,v in zip(T,sol.x) if v>.5]
                print("four-edit projection mask",f,e,ts,flush=True)
                return
    print("total",total,"CPU",process_time()-start)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--seconds",type=float,default=.5)
    main(p.parse_args().seconds)
