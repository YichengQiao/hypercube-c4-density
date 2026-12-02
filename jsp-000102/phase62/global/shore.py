"""Global necessary tests on ordered parity-side degree profiles."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
from itertools import product
import numpy as np, json, sys, time
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]; OLD=J/'phase9/upper'
if not (OLD/'profile683.py').is_file():
    OLD=J/'phase61/upper/prior'
sys.path.insert(0,str(OLD))
from profile683 import profiles
def load(p):return json.loads(p.read_bytes())
def baseline():
    P=list(profiles(683))
    H=np.array([q[1:5] for q in load(OLD/'facets.json')['maxima']],dtype=np.int64)
    Z=np.array([q[5] for q in load(OLD/'facets.json')['maxima']],dtype=np.int64)
    c=load(OLD/'profiles.json');coef=[F(0),*map(F,c['combined_degree_prices'])]
    den=64512000000000; bs=F(c['threshold'])-F(37440,den)
    ceil=lambda a:-(-a.numerator//a.denominator)
    val=np.array([ceil(560*den*sum(a*b for a,b in zip(n,coef))) for n in P],dtype=np.int64)
    lower=ceil(2*560*den*bs)
    hh=np.array([[sum(n[d]*comb(d,j)*comb(8-d,4-j) for d in range(9)) for j in range(1,5)] for n in P],dtype=np.int64)
    keep=np.ones((len(P),len(P)),dtype=bool)
    for plane in load(OLD/'planes.json'):
        z=val+560*int((Z-H@plane).max())+hh@plane
        keep&=z[:,None]+z[None,:]>=lower
    N=np.array(P,dtype=np.int64);ones=N[:,1];full=N[:,8]
    keep&=(ones[:,None]<=full[None,:])&(ones[None,:]<=full[:,None])
    st=np.array([[sum(n[d]*comb(d,j) for d in range(9))*comb(8-j,5-j) for j in range(1,6)] for n in P])
    for *a,b in load(OLD/'star-planes.json'):
        z=st@a;keep&=z[:,None]+z[None,:]<=448*b
    assert keep.sum()==239830
    return P,keep,coef,bs
def main():
 P,keep,_,_=baseline(); n=np.asarray(P,dtype=np.int64); seen=keep.copy()
 for t in range(9):
    need=n@[d*max(0,d-t) for d in range(9)]
    supply=n@[sum(max(0,8-j-t) for j in range(d)) for d in range(9)]
    ok=supply[:,None]>=need[None,:];keep&=ok&ok.T
    print(t,int(keep.sum()))
 # Exact disjoint-neighbour summation, including degree vector lower tails.
 kum=n.cumsum(1); full=n[:,8]
 for k in range(1,6):
    want=8*k; lowest=np.maximum(0,want-kum[:,:8]).sum(axis=1)
    idx=(full==k);ok=~idx[:,None] | (lowest[None,:]<=36*k)
    keep&=ok&ok.T
 print('full',keep.sum(),len(np.where(keep.any(axis=1))[0]))
 return P,keep
if __name__=='__main__':main()
