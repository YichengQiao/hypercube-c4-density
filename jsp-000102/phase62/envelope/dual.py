"""Produce or replay integer combinations separating the 24 four-edit charts."""
import argparse
import hashlib
import json
from pathlib import Path
import time
from coherent import *
from scipy.sparse import csr_matrix,hstack

HERE=Path(__file__).resolve().parent
def charts():
    for n in range(1,6):
        seen=set()
        for fam in combinations(Q,n):
            if fam in seen:continue
            seen.update(orbit(fam))
            if sum(any(x&y==x for y in fam) for x in T)<=15-n:
                yield list(fam),None,data(fam,4,envelope=True)
    for exc in placements(False):
        yield [],list(exc),matrix((),exc)

def integer_rows(mat):
    m=mat.tocsr(copy=True)
    m.sum_duplicates();m.sort_indices()
    v=m.data.astype(np.int64)
    assert np.array_equal(v,m.data)
    return m.astype(np.int64)

def digest(mat,rhs,bds):
    h=hashlib.sha256()
    for a in (mat.shape,mat.indptr,mat.indices,mat.data,rhs,np.asarray(bds).flatten()):
        h.update(np.asarray(a,dtype="<i8").tobytes())
    return h.hexdigest()

def margin(mat,rhs,bds,terms):
    # Python integers only in the proof evaluation.
    acc=[0]*mat.shape[1];target=0;ids=set()
    for i,k in terms:
        assert type(i)==type(k)==int and k>0 and 0<=i<mat.shape[0] and i not in ids
        ids.add(i);target+=k*int(rhs[i])
        for c,v in zip(mat.indices[mat.indptr[i]:mat.indptr[i+1]],mat.data[mat.indptr[i]:mat.indptr[i+1]]):
            acc[int(c)]+=k*int(v)
    return sum(v*(int(bds[i][0]) if v>0 else int(bds[i][1])) for i,v in enumerate(acc))-target

def find(mat,rhs,bds):
    n,m=mat.shape
    res=linprog([0]*m+[1],A_ub=hstack([mat,csr_matrix(-np.ones((n,1)))]),b_ub=rhs,
                bounds=bds+[(0,None)],method="highs")
    assert res.success and res.fun>0
    for scale in [100,1000,10000,1000000,100000000,10000000000]:
        terms=[[i,int(round(-u*scale))] for i,u in enumerate(res.ineqlin.marginals) if round(-u*scale)>0]
        gap=margin(mat,rhs,bds,terms)
        if gap>0:return terms,gap
    raise ValueError("no strictly separating integer vector")

def main(record):
    path=HERE/"dual.json"
    prior=[] if record else json.loads(path.read_bytes())
    out=[];start=process_time()
    for idx,(fam,e,(mat,raw,bds)) in enumerate(charts()):
        m=integer_rows(mat);rhs=np.asarray(raw,dtype=np.int64);assert np.array_equal(raw,rhs)
        if record:terms,_=find(m,rhs,bds)
        else:terms=prior[idx]["terms"]
        gap=margin(m,rhs,bds,terms);assert gap>0
        out.append(dict(fours=fam,exceptions=e,cols=m.shape[1],rows=m.shape[0],
                        matrix_sha256=digest(m,rhs,bds),terms=terms,gap=gap))
    assert len(out)==24
    if record:path.write_text(json.dumps(out,separators=(",",":"))+"\n")
    else:assert out==prior
    print(len(out),"positive integer separations; terms",sum(len(q["terms"]) for q in out),
          "minimum gap",min(q["gap"] for q in out),"CPU",round(process_time()-start,3),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");main(p.parse_args().record)
