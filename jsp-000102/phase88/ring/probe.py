"""Probe the sharpness of the four-parallel obstruction. Variable 1+x is a vertex spin."""
from pathlib import Path
from itertools import combinations,product
from pysat.solvers import Solver
import json,time,sys
D=Path(__file__).resolve().parent
J=range(1,5);K=range(5,8)
def e(x,i):return 257+8*(x&~(1<<i))+i
def solve(exc,add,budget):
    cs=[[1],[e(0,0)]]
    candidates=[]
    for x in range(256):
        star=[e(x,j)for j in range(8)]
        if x in (2,exc):lo=hi=4
        elif any(x>>1==1<<(j-1) for j in J):lo=hi=5
        elif x<=1:lo=hi=6
        else:lo,hi=5,6
        cs.extend(list(s)for s in combinations(star,9-lo))
        cs.extend([-v for v in s]for s in combinations(star,hi+1))
        for i in range(8):
            if x>>i&1:continue
            y=x^(1<<i);ref=(x%2**i).bit_count()&1
            c=e(x,i)
            candidates.append(c)
            for a,b in product(range(2),repeat=2):
                cs.append([(x+1)*(1-2*a),(y+1)*(1-2*b),c*(2*(ref^a^b)-1)])
    for j in J:
        x=2**j
        cs.extend([[e(0,j)],[e(1,j)],[-e(x,0)]])
        for k in list(J)+list(K):
            if k==j:continue
            cs.append([e(x,k),e(x+1,k)])
            if k in J:cs.append([-e(x,k),-e(x+1,k)])
    if add=='P':
        cs.extend([[-e(0,5)],[-e(1,5)]])
        for k in (6,7):cs.append([-e(32,k),-e(33,k)])
        for j in J:cs.extend([[e(1<<j,5)],[e(1+(1<<j),5)]])
    if add=='L':
        cs.extend([[-e(0,5)],[e(1,5)]])
        for j in J:cs.append([-e(1<<j,5),e(1+(1<<j),5)])
        for k in (6,7):cs.append([-e(0,k),-e(32,k)])
    start=time.process_time()
    with Solver(name='cadical195',bootstrap_with=cs)as s:
        s.conf_budget(budget);v=s.solve_limited()
        ans=dict(exc=exc,role=add,status={None:'UNKNOWN',False:'UNSAT_UNCHECKED',True:'SAT'}[v],cpu=time.process_time()-start)
        if v:
            sol=set(s.get_model());A=sorted(x-257 for x in candidates if x in sol)
            assert len(A)==682
            ans['source']=A
    print(exc,add,ans['status'],ans['cpu'],flush=True)
    return ans
if __name__=='__main__':
    work=[solve(x,k,int(sys.argv[1]))for k in ('P','L','none')for x in (3,5)]
    if '--record'in sys.argv:(D/'probe.json').write_text(json.dumps(work,indent=1)+'\n')
