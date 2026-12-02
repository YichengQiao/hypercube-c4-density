"""Replay an edge and square-root certificate with unrounded signed 128-bit pricing."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from resource import RUSAGE_CHILDREN, getrusage
import json
import subprocess
import sys
import tempfile
import time
import root_forms as r

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(r.PRICE))
import joint


def checked_input(data):
    simple,cubic,vertex = (data[k] for k in ("simple","cubic","vertex"))
    bound = 0
    for b,mark,first,t,w in simple:
        assert all(type(k) is int for k in (b,mark,first,t,w))
        assert b in (0,1) and 0<mark<32 and first in (0,1) and 0<t<4 and w>0
        bound += 32*6*w*max(t,4-t)**2
    for b,a,*tail in cubic:
        *z,w=tail
        assert b in (0,1) and a in range(8) and len(z)==8 and w>0
        assert all(type(k) is int for k in [b,a,*tail])
        bound += 32*12*w*max(map(abs,z))**2
    for w,z in vertex:
        assert type(w) is int and w>0 and len(z)==9 and all(type(k) is int for k in z)
        bound += 48*w*max(map(abs,z))**2
    assert bound<2**62
    return bound,simple,cubic,vertex


def calibrate(minima,X,Y,factor,beta,s):
    best=None
    for i,y in minima.items():
        for j,z in minima.items():
            if i>=j: continue
            slope=F(z-y,j-i); a=y-i*slope
            if any(v<a+e*slope for e,v in minima.items()):continue
            c=a+16*beta; ell=slope+F(s,2)
            if Y+32*factor*ell<=0:continue
            u=(X-factor*c)/(Y+32*factor*ell)
            if best is None or u<best[0]:best=(u,i,j,c,ell)
    assert best is not None
    return best


def run(wit,profiles=False):
    tic=time.perf_counter();cpu=time.process_time()
    bound,simple,cubic,vertex=checked_input(json.loads(wit.read_bytes()))
    point=r.PRICE/"lp-witness.json"
    root=r.independent.read(r.PRICE/"lp-joint.json")
    assert sha256(point.read_bytes()).hexdigest()==root["witness_sha256"]
    data,den,*_=joint.table(point)
    assert 8*den==int(root["norm"])
    vertex1=r.independent.read(r.FIVE/"lp-weights.json")["limit"]
    c=list(map(int,vertex1["coefficients"]));s=int(vertex1["slope"])
    poly=r.independent.power_coefficients(c,s)
    beta=F(r.independent.read(r.FIVE/"independent-replay.json")["lp"]["limit"]["certified_beta"])
    assert r.independent.strict_minorant(poly,beta)
    assert 8*max(abs(v) for v in data if v is not None)+16*max(map(abs,c))+r.UNIT*bound<2**126
    masks=r.JSP/"baseline/source/research_asymptotic_20261031/baseline/full_masks.bin"
    assert sha256(masks.read_bytes()).hexdigest()==joint.MASK_HASH
    with tempfile.TemporaryDirectory() as work:
        path=Path(work)
        (path/"price").write_text("\n".join(str(v) if v is not None else "x" for v in data))
        lines=[c,[len(simple)],*simple,[len(cubic)],*cubic,[len(vertex)],*[[w,*z] for w,z in vertex]]
        (path/"config").write_text("\n".join(" ".join(map(str,row)) for row in lines))
        subprocess.run(["g++","-O3","-std=c++20",HERE/"exact_scan.cpp","-o",path/"verify"],check=True)
        raw=subprocess.check_output([path/"verify",masks,path/"price",path/"config",*(["--profiles"] if profiles else [])],text=True)
    rows=[list(map(int,row.split())) for row in raw.splitlines() if not row.startswith("H ")]
    hist=[]
    for row in raw.splitlines():
        if not row.startswith("H "):continue
        _,key,v=row.split()
        h=[(int(key)>>(5*j))&31 for j in range(5)]
        assert sum(h)==16
        hist.append([*h,str(int(v)+sum(k*l for k,l in zip(c,h)))])
    assert len(hist)==(828 if profiles else 0)
    minima={e:g for e,g,m in rows};assert set(minima)==set(range(25))
    X,Y,D=r.independent.transfer_constants();factor=D*F(root["volume"])/F(root["norm"])
    u,i,j,C,L=calibrate(minima,X,Y,factor,beta,s)
    prev=F(r.independent.read(r.FIVE/"independent-replay.json")["lp"]["limit"]["upper"])
    stats=getrusage(RUSAGE_CHILDREN)
    return dict(**({"profiles":hist} if profiles else {}),upper=str(u),decimal=r.independent.decimal(u),previous=str(prev),
                improvement=r.independent.decimal(prev-u),support=[i,j],intercept=str(C),slope=str(L),
                rows=rows,counts=[len(simple),len(cubic),len(vertex)],catalogue=3212821,
                source_sha256=sha256(wit.read_bytes()).hexdigest(),peak_child_KiB=stats.ru_maxrss,
                cpu_s=time.process_time()-cpu+stats.ru_utime+stats.ru_stime,wall_s=time.perf_counter()-tic)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("witness",type=Path);p.add_argument("--out",type=Path)
    p.add_argument("--profiles",action="store_true")
    a=p.parse_args();result=run(a.witness,a.profiles)
    if a.out:a.out.write_text(json.dumps(result,indent=2)+"\n")
    print({k:v for k,v in result.items() if k not in ("rows","profiles")},flush=True)
