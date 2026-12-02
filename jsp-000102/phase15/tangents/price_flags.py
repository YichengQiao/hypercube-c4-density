"""Exact pricing of the recentered edge and vertex forms and the limiting tangent."""
from flags import HERE,JSP,UNIT,read,cube_orbits,increments
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import argparse
import json
import subprocess
import sys
import time
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
if sys.platform=="linux":sys.path.append(str(JSP/"phase9/upper/.deps"))
sys.path.insert(0,str(JSP/"phase13/edge"))
sys.path.insert(0,str(JSP/"phase14/moments"))
import exact
from coupled import support
from square import dec

ANCHOR=F(59088236380735,10**14)
BASE=JSP/"phase13/edge"
def scan():
    addition=increments(read(HERE/"witness.json"))
    raw,den,*_=exact.joint.table(JSP/"phase12/faceprice/lp-witness.json")
    used=set()
    for (_,ids),inc in zip(cube_orbits(),addition,strict=True):
        members=set(ids)
        assert used.isdisjoint(members)
        for k in members:raw[k]+=inc
        used.update(members)
    assert used=={i for i,x in enumerate(raw) if x is not None}
    source=JSP/"phase13/structure/joint.json"
    bound,simple,cubic,vertex=exact.checked_input(read(source))
    assert not simple
    mask=JSP/"baseline/source/research_asymptotic_20261031/baseline/full_masks.bin"
    assert sha256(mask.read_bytes()).hexdigest()==exact.joint.MASK_HASH
    assert 8*max(abs(v) for v in raw if v is not None)+UNIT*bound<2**126
    with TemporaryDirectory() as d:
        d=Path(d)
        (d/"price").write_text("\n".join(str(v) if v is not None else "x" for v in raw))
        cfg=[[0]*5,[0],[len(cubic)],*cubic,[len(vertex)],*[[w,*z] for w,z in vertex]]
        (d/"cfg").write_text("\n".join(" ".join(map(str,k)) for k in cfg))
        subprocess.run(["g++","-O3","-std=c++20",BASE/"exact_scan.cpp","-o",d/"check"],check=True)
        out=subprocess.check_output([d/"check",mask,d/"price",d/"cfg","--profiles"],text=True)
    rows=[]
    for line in out.splitlines():
        if line.startswith("H "):
            _,h,v=line.split()
            counts=[int(h)>>(5*j)&31 for j in range(5)]
            assert sum(counts)==16
            rows.append([*counts,str(int(v))])
    assert len(rows)==828
    return rows


def coefficients(c):
    return [sum(c[j]*comb(4,j)*comb(4-j,k-j)*(-1)**(k-j) for j in range(k+1)) for k in range(5)]


def curve(c):
    f=coefficients(c);t=ANCHOR
    a=f[2]+2*t*f[3]+3*t*t*f[4]
    b=f[3]+2*t*f[4]
    return [a,a+b/2,a+b+f[4]]


def minorant(rows,c):
    mins={}
    for *h,v in rows:
        deg=sum(i*k for i,k in enumerate(h));assert deg%2==0
        e=deg//2;y=int(v)-sum(a*b for a,b in zip(h,c,strict=True))
        mins[e]=min(y,mins.get(e,y))
    assert set(mins)==set(range(25))
    deals=[]
    for i in range(19):
        for j in range(19,25):
            m=F(mins[j]-mins[i],j-i);a=mins[i]-i*m
            if all(y>=a+m*k for k,y in mins.items()):deals.append((a,m,i,j))
    assert deals
    return deals[0]


def fit(rows):
    import numpy as np
    from scipy.optimize import linprog
    c=list(map(int,read(BASE/"degree-witness.json")["c"]))
    a,m,*_=minorant(rows,c)
    unit=10**24
    A=[];B=[]
    for *h,v in rows:
        e=sum(i*k for i,k in enumerate(h))//2
        A.append([*h,1,float(e-32*ANCHOR)])
        B.append(float((int(v)-sum(d*b for d,b in zip(c,h,strict=True))-a-m*e)/unit))
    Q=np.array([curve([F(k==j) for j in range(5)]) for k in range(5)],dtype=float).T
    for j in range(3):
        A.append([*(-Q[j]),0,0]);B.append(float(curve(c)[j]/unit))
    law=[comb(4,j)*float(ANCHOR**j*(1-ANCHOR)**(4-j)) for j in range(5)]
    res=linprog([-16*x for x in law]+[-1,0],A_ub=A,b_ub=B,bounds=[(0,0)]*2+[(None,None)]*5,method="highs")
    assert res.success,res.message
    # A small retreat avoids a boundary curvature certificate after rounding.
    trial=[a+round(float(b)*unit*.999999) for a,b in zip(c,res.x[:5],strict=True)]
    assert min(curve(trial))>0
    return trial


def validate(rows,c,tariff):
    t=F(tariff)
    a,m,i,j=minorant(rows,c)
    v,s,k=support(coefficients(c),ANCHOR)
    C=a+16*v;M=32*m+16*s
    p=read(JSP/"phase12/faceprice/lp-joint.json")
    D=1680*2**46
    with ZipFile(JSP/"phase11/latest/.cache/asymptotic-certificate.zip") as z:
        local=json.loads(z.read("local.json"));B=int(json.loads(z.read("transfer.json"))["floor_used"])
    delta=read(JSP/"phase11/latest/.cache/asymptotic/delta.json")
    K=D*F(p["volume"])/F(p["norm"])
    X=B+t*F(delta["inter"],32*2**46);Y=D-t*local["slope"]
    grid=[(t*k*2**40)//D for k in [local["coeff"][0],*local["primary_blocks"]]]
    assert grid==read(JSP/"phase14/transfer/five-share.json")["retained_rounding_grid"]
    assert Y+K*M>0
    u=(X-K*C)/(Y+K*M)
    return dict(upper=str(u),decimal=dec(u),gain_over_phase14=dec(F(read(JSP/"phase14/transfer/five-share.json")["upper"])-u),
                contacts=[i,j],payoff_intercept=str(C),payoff_density=str(M),quartic=list(map(str,coefficients(c))),
                anchor=str(ANCHOR),vertex_intercept=str(v),vertex_slope=str(s),curvature=str(k),
                X=str(X),J=str(Y),K=str(K),tariff=str(t))


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--save",action="store_true");p.add_argument("--fit",action="store_true")
    args=p.parse_args();rows=scan();rp=HERE/"profiles.json";wp=HERE/"degree.json";fp=HERE/"checked.json"
    if args.save:rp.write_text(json.dumps(rows,separators=(",",":"))+"\n")
    else:assert rows==read(rp)
    if args.fit:wp.write_text(json.dumps(fit(rows))+"\n")
    slope=read(JSP/"phase14/transfer/five-share.json")["slope"]
    result=validate(rows,read(wp),slope)
    if args.save:fp.write_text(json.dumps(result,indent=2)+"\n")
    else:assert read(fp)==result
    print(result["decimal"],result["gain_over_phase14"],result["contacts"])
