"""Short integer moment witnesses from fractional directions; every retained cut is checked exactly."""
from collections import Counter
from pathlib import Path
import gzip,json,sys,time,os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase9/upper/.deps'))
import numpy as np
import cuts,exact
def main():
    start=time.process_time();A=cuts.atoms();H,ids=cuts.instances()
    Y=np.array(json.loads((D/'cuts.json').read_bytes())['vectors'],dtype=np.int32).T
    lim=np.sort(A@Y,axis=0)[-34:].sum(axis=0)
    live=np.all(H@Y<=lim,axis=1)
    n=16;J=np.array([i for i,j in exact.E]);K=np.array([j for i,j in exact.E])
    div=np.array(exact.axis);cs=H[:,div].sum(axis=2)//4;S=np.zeros((len(H),16,16),np.int32)
    S[:,J,K]=H;S[:,K,J]=H;S[:,range(16),range(16)]=cs
    S=34*S-(cs[:,:,None]*cs[:,None,:]);assert np.max(np.abs(S))<2**14
    proofs={}
    for i in np.flatnonzero(live):
        if not live[i]:continue
        vals,eig=np.linalg.eigh(S[i].astype(np.float64))
        # Only integer witness vectors enter the proof.
        found=False
        for k in range(4):
            x=eig[:,k];x=x-np.median(x);x=x/max(1e-10,np.max(np.abs(x)))
            for scale in (1,2,3,4,6,9,16,32,64):
                coef=np.rint(x*scale).astype(np.int64)
                v=coef@(S[i]@coef);r=(cs[i]@coef)%34
                if v>=r*(34-r):continue
                rd=(cs@coef)%34
                hit=np.einsum('i,nij,j->n',coef,S,coef,optimize=True) < rd*(34-rd)
                live &= ~hit
                proofs[tuple(coef.tolist())]=None;found=True;break
            if found:break
    stat=dict(vectors=sorted(proofs),left=int(sum(live)),remaining_orbits=len({ids[i][0] for i in np.flatnonzero(live)}))
    (D/'moments.json').write_text(json.dumps(stat,separators=(',',':'))+'\n')
    print(len(proofs),sum(live),stat['remaining_orbits'],time.process_time()-start)
if __name__=='__main__':main()

