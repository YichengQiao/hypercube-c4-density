"""Separate the conditional quadratic reserve on actual near-facet configurations."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
import argparse,json,resource,time,sys
from traces import J,HERE,read,facts
from scoring import ingredients,fit,face_counts
from overlap import decimal
def inputs():
    sample,nums=ingredients();counts=face_counts(sample);tr=facts()
    assert [h for h,_,_ in tr]==[h for h,*_ in sample]
    return sample,counts,[set(x) for _,x,_ in tr],nums
def calc(data,nums,protect,counts,A,b,weights,opt):
    t,K,d,N,d0,I0=nums
    lines=[]
    for (h,x,a,info,boards),qt,e in zip(data,protect,counts,strict=True):
        vals=[(k,raw-(1<<39)*(p6 if j in qt else A-b*e[j])) for j,(k,raw,p6) in enumerate(info)]
        assert all(z>=0 for _,z in vals)
        lines.append((h,x,a,vals,[(0,0,y) for y in boards]))
    if opt:weights=fit(lines)
    rho=Q(0);critical=[]
    for h,x,a,vals,boards in lines:
        for _,_,q in boards:
            c=K*sum(z*(2*weights[k]-int(bool(q>>j&1))*weights[k]**2) for j,(k,z) in enumerate(vals))/4200
            denom=t*a+c;assert denom>0
            val=x/denom
            if val>rho:rho=val;critical=[]
            if val==rho:critical.append([h,q])
    assert all(x<=rho*t*Q(f) for h,x,f,_ in read(J/'phase45/high/catalog.json') if h not in {c[0] for c in data})
    Kp=K*Q(2**40,600)
    dd=(1-rho)*d0+rho*(d-192*b*Kp);assert dd>0
    upper=((1-rho)*I0+rho*(N-A*Kp))/dd
    return upper,rho,weights,critical
if __name__=='__main__':
    data,ec,pr,nums=inputs();u0=Q(read(J/'phase47/high/joint.json')['checked']['upper'])
    w={k:Q(z) for k,z in read(J/'phase47/high/joint-witness.json')['weights'].items()}
    for A in [340722117361652,435216862015273,463565285411360,475000000000000,482000000000000]:
        u,r,l,qs=calc(data,nums,pr,ec,Q(A),Q(0),w,True)
        print(A,decimal(u),float(u0-u),[h[-6:] for h,m in qs][:2],flush=True)

