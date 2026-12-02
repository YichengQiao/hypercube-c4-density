"""Test rationally relaxable projection constraints after fixing the rank-four family."""
from itertools import combinations
from pathlib import Path
import sys, os
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"phase9/upper/.deps"))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
V=range(128)
r=[x.bit_count() for x in V]
T=[x for x in V if r[x]==3]
Q=[x for x in V if r[x]==4]
W=[x for x in V if r[x]<=4]
P=[21,15,6,-3,-9,-9,0,21]
A=[21,15,11,9,9,11,15,21]
def orbit(fam):
    seen={fam};todo=[fam]
    while todo:
        f=todo.pop()
        for i in range(6):
            new=tuple(sorted(((x^(3<<i)) if (x>>i^x>>(i+1))&1 else x) for x in f))
            if new not in seen:
                seen.add(new);todo.append(new)
    return seen
def data(fam,t, fixed=None, envelope=False):
    total=40+t; levels=total-29
    maybe=[x for x in W if r[x]<4 or x in fam]
    n=len(T)+len(maybe)+84
    ix={x:i for i,x in enumerate(T)}
    ei={x:i+len(T) for i,x in enumerate(maybe)}
    def z():return np.zeros(n)
    rows=[];rhs=[]
    def add(row,b):rows.append(row);rhs.append(b)
    def eq(row,b):add(row,b);add(-row,-b)
    row=z();row[:35]=1;eq(row,levels-len(fam))
    row=z()
    for x in maybe:row[ei[x]]=1
    eq(row,t)
    score=252-3*levels-6*len(fam)
    row=z()
    for x in maybe:row[ei[x]]=-A[r[x]]
    add(row,147-score)
    for x in T:
        row=z();row[ei[x]]=1;row[ix[x]]=-1;add(row,0)
    bounds=[(int(any(x&y==x for y in fam)),1) for x in T]
    bounds+=[((int(x in fixed),)*2 if fixed is not None else (0,1)) for x in maybe]
    bounds+=[(0,132)]*84
    for k,(i,j) in enumerate(combinations(range(7),2)):
        plane=z()
        for b in range(4):
            v=len(T)+len(maybe)+4*k+b;plane[v]=-1
            cell=[x for x in maybe if ((x>>i&1)*2+(x>>j&1))==b]
            known=sum(r[x]!=3 for x in cell)
            holes=z()
            for x in cell:
                if x in ix:holes[ix[x]]+=1
                holes[ei[x]]-=1
            row=holes.copy();row[v]+=1;add(row,144-known)
            row=-4*holes;row[v]+=1;add(row,112+4*known)
            if envelope:
                static=0
                row=z();row[v]=1
                for x in cell:
                    coef=4-r[x]+b.bit_count()
                    if x in ix:row[ix[x]]-=coef
                    else:static+=coef
                    row[ei[x]]-=1
                add(row,112+static)
            if fixed is not None and envelope:
                # For this fixed exception set only rank-three memberships can vary.
                row=-4*holes;row[v]+=1
                inside=0
                owned=set(cell)-set(fixed)
                for x in owned:
                    for k0 in range(7):
                        y=x|(1<<k0)
                        if x==y or y not in owned:continue
                        if x in ix:row[ix[x]]+=1
                        elif y in ix:row[ix[y]]+=1
                        else:inside+=1
                add(row,112+4*known-inside)
        add(plane,-513)
    return csr_matrix(rows),np.asarray(rhs),bounds
def main(t, envelope=False):
    for n in (range(2,5) if t==3 else range(6)):
        seen=set(); feasible=0;tested=0
        for fam in combinations(Q,n):
            if fam in seen:continue
            seen.update(orbit(fam))
            if sum(any(x&y==x for y in fam) for x in T)>11+t-n:continue
            mat,rhs,bds=data(fam,t,envelope=envelope)
            result=linprog(np.zeros(len(bds)),A_ub=mat,b_ub=rhs,bounds=bds,method="highs")
            assert result.status in (0,2)
            feasible+=result.success;tested+=1
            if result.success and feasible==1:print("example LP survives",fam,flush=True)
        print("rank4",n,"tested",tested,"LP feasible",feasible,flush=True)
if __name__=="__main__":main(int(sys.argv[1]) if len(sys.argv)>1 else 3,"--envelope" in sys.argv)
