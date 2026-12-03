"""Moment matrix of the 34 absent three-stars; every row fixes five signed normals."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from functools import cache
import gzip,json,sys
import exact
D=Path(__file__).resolve().parent
def projection(w,word):
    from collections import Counter
    R=Counter(w)
    # c=k+x; h_F=160-(158+c-3 ceil(k/2)-3r)
    h=[2-k-int(a)+3*((k+1)//2)+3*R[16*u+v] for a,(u,v),k in zip(word,exact.E,exact.B)]
    diag=[sum(h[j] for j in ids)//4 for ids in exact.axis]
    assert all(4*diag[u]==sum(h[j] for j in ids) for u,ids in enumerate(exact.axis))
    assert sum(diag)==170 and min(h)>=0
    return h,diag
if __name__=='__main__':
    import os
    os.environ['OPENBLAS_NUM_THREADS']='1'
    sys.path.insert(0,str(D.parents[1]/'phase9/upper/.deps'))
    import numpy as np
    A=np.zeros((16,16));cnt=0;bad=0;n=0;m=0;mineig=1e9
    for j,g,w,choices in json.loads(gzip.decompress((D/'exact-pairs.json.gz').read_bytes())):
        valid=0
        for word in choices:
            h,d=projection(w,word)
            np.fill_diagonal(A,d)
            for (a,b),v in zip(exact.E,h):A[a,b]=A[b,a]=v
            lo=np.linalg.eigvalsh(A)[0];mineig=min(mineig,lo)
            bad+=lo<-1e-7;cnt+=1;valid+=lo>=-1e-7
        n+=1;m+=valid>0
    print(cnt,bad,n,m,mineig)

