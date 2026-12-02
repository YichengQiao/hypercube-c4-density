"""Independent four-face pullbacks and two-limb integer minimization for the joint bound."""
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from pathlib import Path
import argparse
import json
import os
import time
os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np
import joint
from four import HERE, JSP, MASK_HASH, check, refine
from gram_features import cube_orbits,histogram_rows
from edge_flags import edge_pairs


def labelled_catalogue():
    source=JSP/"baseline/source/research_asymptotic_20261031/baseline/full_masks.bin"
    assert sha256(source.read_bytes()).hexdigest()==MASK_HASH
    masks=np.fromfile(source,"<u4")
    assert len(masks)==3212821 and np.all(masks[1:]>masks[:-1])
    classes=cube_orbits()
    ids=np.full(4096,255,dtype=np.uint8)
    for i,(_,labels) in enumerate(classes): ids[labels]=i
    assert np.sum(ids!=255)==2902
    e3=check.direct.edges(3)
    e4=[(2*i,2*i+1) for i in range(8)]+[(2*u+k,2*v+k) for k in (1,0) for u,v in e3]
    rows=np.empty((8,len(masks)),dtype=np.uint8)
    bytes4=masks.view(np.uint8).reshape(-1,4).T
    for axis in range(4):
        for val in (0,1):
            vertices=[v for v in range(16) if (v>>axis)&1==val]
            at=[e4.index((vertices[u],vertices[v])) for u,v in e3]
            part=np.zeros(len(masks),dtype=np.uint16)
            for byte in range(4):
                lookup=np.array([sum(((x>>(p%8))&1)<<j for j,p in enumerate(at) if p//8==byte) for x in range(256)],dtype=np.uint16)
                part|=lookup[bytes4[byte]]
            rows[2*axis+val]=ids[part]
    assert np.max(rows)<99
    edge=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)[bytes4].sum(axis=0,dtype=np.uint8)
    return masks,rows,edge


def orbit_prices(witness):
    weights,primary,V,B,t,s,I,raw=joint.inputs()
    data=json.loads(witness.read_bytes())
    check.grouped.weights=lambda:weights
    charges,den=check.grouped.charge(data["tangent"])
    unit=den//(48*2**62)
    common=lcm(unit,*(w.denominator for w in primary))
    types=check.terms(); forms=[]
    for (k,ids,scale,adj),w in zip(types,data["cop"],strict=True):
        selected=set(w["S"]);neighbors={j for i in selected for j in adj[i]}
        assert selected.isdisjoint(neighbors) and w["y"]>=0
        signed={m:c*((i in selected)-(i in neighbors)) for i,(m,c) in enumerate(zip(ids,scale,strict=True))}
        forms.append((k,w["y"],signed))
    grams=np.frombuffer(raw,dtype="<i8")
    off=0
    more=[]
    for n,ray,coef in zip([240,212,187,190,170,9],data["primary"],primary,strict=True):
        y=list(map(int,ray))
        rows=grams[off:off+n*n].reshape(n,n)
        # Squared-norm difference, independent of the dot-product implementation.
        more.append([int(common*coef)*sum(int(r)**2-(int(r)-z)**2 for r,z in zip(row,y,strict=True)) for row in rows])
        off+=n*n
    prices=[]
    for (h,row),(g,edges) in zip(histogram_rows(),edge_pairs(),strict=True):
        assert h==g
        value=charges[h]
        value-=unit*sum(c*v[i]*v[j] for (b,i,j),c in edges.items() for v in data["edge_vectors"][b])
        for root,theta,terms in forms:
            value+=unit*sum(c*(2*theta*terms.get(m,0)-theta**2) for m,c in row[root].items())
        value=value*(common//unit)+sum(c*more[k][m] for k,counts in enumerate(row) for m,c in counts.items())
        prices.append(value)
    return prices,48*common*2**62


def run(witness,receipt):
    tick=time.perf_counter()
    masks,ids,edges=labelled_catalogue()
    prices,den=orbit_prices(witness)
    radix=1<<54
    a,b=zip(*(divmod(v,radix) for v in prices))
    assert max(abs(x) for x in a)*8+8<1<<63 and 8*radix<1<<63
    lo=np.array(b,dtype=np.int64)[ids].sum(axis=0)
    hi=np.array(a,dtype=np.int64)[ids].sum(axis=0)+lo//radix
    lo%=radix
    minimum={}
    for e in range(25):
        group=np.where(edges==e)[0]
        high=hi[group].min()
        group=group[hi[group]==high]
        low=lo[group].min()
        minimum[e]=int(high)*radix+int(low)
    doc=json.loads(receipt.read_bytes())
    assert {str(e):str(y) for e,y in minimum.items()}==doc["minima"] and 8*den==int(doc["norm"])
    _,_,V,B,t,s,I,_=joint.inputs()
    A,L=F(doc["A"]),F(doc["L"])
    assert all(v>=A+e*L for e,v in minimum.items())
    assert all(minimum[e]==A+e*L for e in doc["support"])
    X=B+t*F(I,32*refine.S);Y=refine.D-t*s
    scale=refine.D*V/(8*den)
    assert Y+32*scale*L>0 and F(doc["upper"])==(X-scale*A)/(Y+32*scale*L)
    return dict(upper=doc["upper"],q4_orbits=len(masks),legal_q3_orbits=len(prices),equal_minima_by_size=len(minimum),
                mask_sha256=MASK_HASH,elapsed_s=time.perf_counter()-tick)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--witness",type=Path,default=HERE/"witness.json")
    p.add_argument("--receipt",type=Path,default=HERE/"joint.json")
    p.add_argument("--out",type=Path)
    a=p.parse_args(); res=run(a.witness,a.receipt)
    if a.out:a.out.write_text(json.dumps(res,indent=2)+"\n")
    print(res)
