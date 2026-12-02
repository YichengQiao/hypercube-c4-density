"""Check a joint certificate from the seven-face score and the four-face price envelope."""
from array import array
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import argparse
import json
import subprocess
import sys
import time

from four import HERE, JSP, TRANSFER, MASK_HASH, check, refine, three_prices

FACTOR_HASH = "605490f2ec8e18d17179cd7a207fe91c70af05ed9e4017caba08bc7c05356e3c"


def inputs():
    _, B, _, s, I, _, v = refine.inputs()
    t = F(json.loads((JSP/"phase11/frontier8/round-five.json").read_bytes())["slope"])
    with ZipFile(JSP/"phase11/latest/.cache/asymptotic-certificate.zip") as archive:
        local=json.loads(archive.read("local.json"))
        with ZipFile(BytesIO(archive.read("parent.zip"))) as parent:
            factors=parent.read("primary-four/factors.bin")
            assert sha256(factors).hexdigest()==FACTOR_HASH
            assert parent.read("cop_terms_general.txt")==parent.read("primary-four/cop_terms_general.txt")
            assert sha256(parent.read("scaled_scores.bin")).hexdigest()=="647041cc5386da22b4d65dcee4aa9bab09434699a27906be409257201490c88a"
    lam,mu=local["coeff"]
    blocks=local["primary_blocks"]
    assert mu==0 and len(blocks)==7 and blocks[-1]==0 and min(blocks)>=0
    def below(k):
        x=t*k/refine.D
        return F((x*(1<<40)).__floor__(),1<<40)
    v=list(v)
    v[2]+=below(lam)
    V=sum(v)
    return [x/V for x in v],[below(k)/V for k in blocks[:6]],V,B,t,s,I,factors


def table(witness):
    w,primary_weights,V,B,t,s,I,factors=inputs()
    old,den=three_prices(witness,w)
    W0=den//(48*2**62)
    W=lcm(W0,*(q.denominator for q in primary_weights))
    data=json.loads(witness.read_bytes())
    # The additional six Gram terms have their own tangent for each root block.
    masks,views,flags,sym,dims=check.direct.lookups()
    allrows=array("q")
    assert sys.byteorder=="little" and allrows.itemsize==8
    allrows.frombytes(factors)
    blocks=[]; offset=0
    for n,y,q in zip(dims,data["primary"],primary_weights,strict=True):
        assert len(y)==n and all(type(c) is int for c in y)
        length=sum(c*c for c in y)
        rows=[]
        for i in range(n):
            piece=allrows[offset+i*n:offset+(i+1)*n]
            rows.append(int(W*q)*(2*sum(c*d for c,d in zip(y,piece,strict=True))-length))
        blocks.append(rows)
        offset+=n*n
    assert offset==len(allrows)
    marked={}
    for h,(root,v,*_) in flags.items():
        z=blocks[5][v]
        if root is not None:
            k,i=root; z+=(8//sym[k])*blocks[k][i]
        marked[h]=z
    out=[None]*4096
    for h in masks:
        orbit=[f[0][h&15]|f[1][(h>>4)&15]|f[2][h>>8] for f in views]
        out[h]=old[h]*(W//W0)+sum(marked[q] for q in orbit)
    assert max(abs(out[h]) for h in masks).bit_length()+3<127
    return out,48*W*2**62,V,B,t,s,I


def run(witness):
    tick=time.perf_counter()
    out,den,V,B,t,s,I=table(witness)
    masks=JSP/"baseline/source/research_asymptotic_20261031/baseline/full_masks.bin"
    assert sha256(masks.read_bytes()).hexdigest()==MASK_HASH
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        (work/"price").write_text("\n".join("x" if v is None else str(v) for v in out))
        subprocess.run(["g++","-std=c++20","-O2",HERE/"scan.cpp","-o",work/"scan"],check=True)
        scan=subprocess.check_output([work/"scan",masks,work/"price"],text=True)
    h={}; arg={}
    for row in scan.splitlines():
        e,z,m=map(int,row.split());h[e]=z;arg[e]=m
    assert set(h)==set(range(25))
    X=B+t*F(I,32*refine.S); Y=refine.D-t*s
    unit=Y*8*den/(refine.D*V)
    upper,(i,j,A,L)=check.grouped.calibrate(h,unit,X/Y,32)
    assert all(y>=A+e*L for e,y in h.items())
    assert Y+32*refine.D*V*L/(8*den)>0
    assert upper==(X-refine.D*V*A/(8*den))/(Y+32*refine.D*V*L/(8*den))
    old=F(json.loads((TRANSFER/"final.json").read_bytes())["upper"])
    return dict(upper=str(upper),decimal=refine.dec(upper),reduction=refine.dec(old-upper),
                volume=str(V),norm=str(8*den),A=str(A),L=str(L),support=[i,j],
                minima={e:str(x) for e,x in h.items()},argmin=arg,legal_four_types=3212821,
                witness_sha256=sha256(witness.read_bytes()).hexdigest(),elapsed_s=time.perf_counter()-tick)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--witness",type=Path,default=HERE/"witness.json")
    p.add_argument("--out",type=Path)
    a=p.parse_args(); result=run(a.witness)
    if a.out:a.out.write_text(json.dumps(result,indent=2)+"\n")
    print(result["upper"],result["decimal"],result["reduction"],flush=True)
