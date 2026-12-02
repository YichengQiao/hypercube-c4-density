"""Discover an integer Farkas vector for each infeasible rank-three chart."""
from refine import table,get,mkrow,HERE,subfaces
from refine4 import absorb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import hstack,csr_matrix
import json
def find(rows,bounds):
    mat,rhs=mkrow(rows);n=len(rows)
    res=linprog([0]*56+[1],A_ub=hstack([mat,csr_matrix(-np.ones((n,1)))]),b_ub=rhs,bounds=bounds+[(0,None)])
    assert res.success
    if res.fun<1.e-7:return
    for scale in (24,60,120,840,10000,100000,1000000,100000000):
        terms=[[j,int(round(-v*scale))] for j,v in enumerate(res.ineqlin.marginals) if round(-v*scale)>0]
        cc=[0]*56;rhs=0
        for j,w in terms:
            r,b=rows[j];rhs+=w*b
            for i,c in r.items():cc[i]+=w*c
        gap=sum(min(c*a,c*b) for c,(a,b) in zip(cc,bounds))-rhs
        if gap>0:return terms,gap
    raise ValueError("no integer separator")
def main():
    _,ids=table();out=[]
    for i in ids:
        m,p,rows,box,names,o=get(i)
        if i==2613:
            for d,f in ((3,"refine2613r.json"),(4,"pricing2613.json")):
                path=HERE/f
                if path.exists():
                    extra=json.loads(path.read_bytes())
                    absorb(rows,list(subfaces(m,p,o,d)),extra)
                    names.extend([[d+10,*row] for row in extra])
        ans=find(rows,box)
        if ans:
            terms,gap=ans
            # Store the face and tariff, independently of matrix row order.
            out.append({"id":i,"terms":[[names[j],w] for j,w in terms],"gap":gap})
            print(i,gap,len(terms))
    (HERE/"dual.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
if __name__=="__main__":main()
