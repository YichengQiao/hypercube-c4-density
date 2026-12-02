"""Bounded pilot of orbit-averaged necessary inequalities on rank-two masks."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import argparse,json,gzip,sys,time,os,random
os.environ["OPENBLAS_NUM_THREADS"]="1";os.environ["OMP_NUM_THREADS"]="1"
D=Path(__file__).resolve().parent
sys.path[:0]=[str(D.parent/"transfer"),str(D.parents[1]/"phase9/upper/.deps")]
from audit import caps
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
class Matrix:
    def __init__(self,p,axes):
        self.orbits=[];self.slot={};self.proj=[]
        for x in range(128):
            z=0
            for k,a in enumerate(axes):
                if x>>k&1:z^=a
            self.proj.append(z)
        assert {x for x,z in enumerate(self.proj) if z==0}==set(p)
        for k in range(7):
            for x in range(128):
                if x>>k&1 or (k,x) in self.slot:continue
                o=sorted({(k,(x^z)&~(1<<k)) for z in p});i=len(self.orbits);self.orbits.append(o)
                assert len(o)==4
                for s in o:self.slot[s]=i
        self.box=[(self.proj[x],self.proj[x^(1<<k)]) for ((k,x),*_) in self.orbits]
        rows=[];self.spec=[]
        for k in range(7):
            t={j:1 for j,o in enumerate(self.orbits) if o[0][0]==k}
            for w in [1,-1]:rows.append({j:c*w for j,c in t.items()});self.spec.append((0,[85*w]))
        for d in range(2,7):
            for ds in combinations(range(7),d):
                a=sum(1<<k for k in ds)
                for r in range(128):
                    if r&a or min((r^z)&~a for z in p)!=r:continue
                    xs=[x for x in range(128) if x&~a==r]
                    cs=Counter(self.slot[k,x] for k in ds for x in xs if not x>>k&1)
                    rows.append(dict(cs));self.spec.append((d,[self.proj[x] for x in xs]))
        self.mat=csr_matrix([[r.get(j,0) for j in range(112)] for r in rows])
    def check(self,m,models):
        bits=[(m>>i)&1 for i in range(32)];rhs=[]
        for d,xs in self.spec:
            if not d:rhs.append(xs[0]);continue
            if d<=4:b=models[d][sum(bits[x]<<i for i,x in enumerate(xs))]
            else:
                h=sum(bits[x] for x in xs);b=min(112,100+h) if d==5 else min(264,240+h)
            rhs.append(4*b)
        box=[(0,4*(1+(bits[x]|bits[y]))) for x,y in self.box]
        r=linprog(np.zeros(112),A_ub=self.mat,b_ub=rhs,bounds=box)
        return int(r.status)
def main():
    a=argparse.ArgumentParser();a.add_argument("--samples",type=int,default=12);opt=a.parse_args()
    start=time.process_time();groups=json.loads((D/"count.json").read_bytes())["checked"]["classes"]
    front=json.loads(gzip.decompress((D/"front.json.gz").read_bytes()));models={d:caps(d) for d in [2,3,4]}
    rng=random.Random(683);ledger=[]
    for idx,c in enumerate(groups):
        mat=Matrix(c["space"],c["physical_axes"]);pool=[q for q in front if q[0]==idx]
        for _,w,n in rng.sample(pool,min(opt.samples,len(pool))):
            status=mat.check(int(w,16),models);ledger.append([idx,w,n,status])
        print(idx,len(pool),Counter(r[3] for r in ledger if r[0]==idx),round(time.process_time()-start,3),flush=True)
    out={"rows":ledger,"cpu_s":round(time.process_time()-start,3),"meaning":"0 real relaxation feasible, 2 solver infeasible; pilot only, no signed certificates"}
    (D/"lp-pilot.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
if __name__=="__main__":main()
