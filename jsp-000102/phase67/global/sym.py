"""Close the physical face cuts under all 72 automorphisms of the rooted coordinates."""
from itertools import combinations
from pathlib import Path
import gzip,json,sys,time,os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parents[1]/'phase9/upper/.deps'))
import numpy as np
import verify,gram,exact,boards446
def main(rec):
    st=time.process_time()
    atoms=verify.physical_triples()
    A=np.zeros((len(atoms),len(exact.E)),dtype=np.int32)
    for i,row in enumerate(atoms):A[i,list(row)]=1
    y=json.loads((D/'cuts.json').read_bytes())['vectors']
    a=json.loads((D/'moments.json').read_bytes())['vectors']
    raw=json.loads(gzip.decompress((D/'verified.json.gz').read_bytes()))
    h=[];ds=[]
    for j,g,w,cs in raw:
        for c in cs:
            h0,d=gram.projection(w,c);h.append(h0);ds.append(d)
    h=np.array(h,dtype=np.int32);d=np.array(ds,dtype=np.int32)
    fy=np.array(y,dtype=np.int32)
    thresh=np.sort(A@fy.T,axis=0)[-34:].sum(axis=0)
    out=np.ones(len(h),dtype=bool)
    indices=np.arange(len(h))
    for p in boards446.maps():
        trans=lambda i:2*p[i//2]+i%2
        ix=[exact.IX[tuple(sorted((trans(u),trans(v))))] for u,v in exact.E]
        t=h[np.ix_(indices,ix)]
        # Even the absolute sum of every int32 product is <112*4096*160.
        assert max(abs(z) for yy in y for z in yy)<=4096 and np.max(np.abs(t))<=160
        passed=np.all(t@fy.T<=thresh,axis=1)
        for v in a:
            co=np.array(v,dtype=np.int64)
            diag=d[np.ix_(indices,[trans(i) for i in range(16)])]
            first=diag@co
            sec=diag@(co*co) + 2*t@np.array([co[u]*co[b] for u,b in exact.E])
            rem=first%34
            assert np.max(np.abs(first))<2**20 and np.max(np.abs(sec))<2**35
            passed&=34*sec-first*first>=rem*(34-rem)
        out[indices[~passed]]=False
        indices=indices[passed]
    offset=0;left=[]
    for j,g,w,cs in raw:
        rr=[c for c,b in zip(cs,out[offset:offset+len(cs)]) if b];offset+=len(cs)
        if rr:left.append([j,g,w,rr])
    data=json.dumps(left,separators=(',',':')).encode()
    dest=D/'sym.json.gz'
    if rec:dest.write_bytes(gzip.compress(data,mtime=0))
    else:assert gzip.decompress(dest.read_bytes())==data
    from hashlib import sha256
    groups=sorted({g for _,g,_,_ in raw})
    summary=dict(orbits=len(left),fillings=len(indices),by_group=[
        [g,sum(1 for _,b,_,_ in left if b==g),sum(len(cs) for _,b,_,cs in left if b==g)] for g in groups],
        uncompressed_sha256=sha256(data).hexdigest())
    if rec:(D/'sym.json').write_text(json.dumps(summary,indent=1)+'\n')
    else:assert json.loads((D/'sym.json').read_bytes())==summary
    print(len(indices),len(left),time.process_time()-st)
if __name__=='__main__':main('--record' in sys.argv)

