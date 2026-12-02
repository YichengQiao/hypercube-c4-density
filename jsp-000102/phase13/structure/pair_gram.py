"""Four-face prices with two full coordinate squares at a common sampled vertex."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import os
import sys
import time

HERE = Path(__file__).resolve().parent
JSP = HERE.parents[1]
EDGE = HERE.parent / "edge"
if sys.platform == "linux":
    sys.path.append(str(JSP / "phase9/upper/.deps"))
sys.path.insert(0, str(EDGE))
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
import root_forms


def swap(k):
    return ((k&5)<<1) | ((k&10)>>1)


TYPES = sorted({min(k, swap(k)) for k in range(15)})
assert len(TYPES) == 9


def fetch_base(witness):
    masks, edge_count, scores, flags, old, a, slope, beta, s = root_forms.get_data()
    h = json.loads(witness.read_bytes())
    assert (h["grid"], h["unit"]) == (root_forms.GRID, root_forms.UNIT)
    specs, forms = root_forms.forms()
    rows = {tuple(r[:-1]): r[-1] for r in h["forms"]}
    assert len(rows) == len(h["forms"]) and rows.keys()<=set(specs)
    coeffs = [rows.get(k, 0) for k in specs]
    assert all(type(c) is int and c >= 0 for c in coeffs)
    assert sum(coeffs)*6*h["grid"]**2 < 2**60
    table = forms.astype(np.int64) @ np.array(coeffs, dtype=np.int64)
    residual = root_forms.minimum_array(edge_count, scores, flags, table, h["slope"])
    return masks, edge_count, residual, old, a+16*beta, slope+Fraction(s,2)+h["slope"]*h["unit"]


def square_pairs(masks):
    edges = root_forms.physical_edges()
    axis = (1,2,4,8)
    canonical = np.array([TYPES.index(min(k,swap(k))) if k<15 else 99 for k in range(16)],dtype=np.uint8)
    def bit(v,j):
        lo,hi=sorted((v,v^j))
        return ((masks >> edges.index((lo,hi))) & 1).astype(np.uint8)
    pairings = [((1,i),tuple(j for j in axis if j not in (1,i))) for i in axis[1:]]
    out = np.empty((48,len(masks)),dtype=np.uint8)
    for v in range(16):
        flags = {}
        for i,j in combinations(axis,2):
            word=bit(v,i)+2*bit(v,j)+4*bit(v^j,i)+8*bit(v^i,j)
            flags[i,j]=canonical[word]
            assert np.max(flags[i,j]) < 9
        for k,(p,q) in enumerate(pairings):
            out[3*v+k] = 9*flags[p]+flags[q]
    return out


def price(edges, base, idx, lut, slope):
    assert max(abs(int(v)) for v in lut)*48+32*abs(slope)+max(abs(int(base.min())),abs(int(base.max()))) < 2**62
    r = base - slope*edges.astype(np.int64)
    for row in idx:
        r -= lut[row]
    return r


def rays():
    # Include signed contrasts and tangents of single-coordinate mass.
    out = set()
    for i,j in combinations(range(9),2):
        for w in (1,2):
            v = [0]*9
            v[i],v[j] = w,-1
            out.add(tuple(v));out.add(tuple(v[::-1]))
    for i in range(9):
        for off in (1,2,3):
            v = [-off]*9
            v[i] += 4
            out.add(tuple(v))
    return sorted(out)


def terms(vectors):
    v = np.array(vectors,dtype=np.int64)
    mat = (v[:,:,None]*v[:,None,:]).reshape(-1,81).T
    return mat


def fit(edges, base, idx, limit=14):
    from scipy.optimize import linprog
    unit = 10**9
    x0 = 32*.59088236384
    low = [np.flatnonzero(edges==k) for k in range(25)]
    active = set()
    for group in low:
        active.update(group[np.argsort(base[group])[:8]].tolist())
    vectors = rays()
    best = None
    for it in range(limit):
        positions = np.array(sorted(active))
        obs = np.array([np.bincount(row,minlength=81) for row in idx[:,positions].T])
        tbl = terms(vectors)
        feat = obs @ tbl
        eq = np.column_stack((feat,np.ones(len(obs)),edges[positions]-x0))
        res=linprog([0.]*len(vectors)+[-1.,0.],A_ub=eq,b_ub=base[positions]/unit,
                    bounds=[(0,4)]*len(vectors)+[(None,None)]*2,method="highs")
        assert res.success, res.message
        coeff = np.rint(np.maximum(res.x[:-2],0)*unit).astype(np.int64)
        slope = int(np.rint(res.x[-1]*unit))
        trial = price(edges,base,idx,tbl @ coeff,slope)
        g=int(trial.min()); objective=g+slope*x0
        if best is None or objective>best[0]:
            best=(objective,[[int(c),list(v)] for c,v in zip(coeff,vectors) if c],slope)
        gram=(-res.ineqlin.marginals @ obs).reshape(9,9)
        vals,vecs=np.linalg.eigh((gram+gram.T)/2)
        added = False
        for val,v in zip(vals,vecs.T):
            if val < -1e-5:
                z=tuple(np.rint(9*v/max(abs(v))).astype(int).tolist())
                if z not in vectors and tuple(-x for x in z) not in vectors:
                    vectors.append(z);added=True
        new=set()
        for group in low:
            new.update(group[np.argpartition(trial[group],min(3,len(group)-1))[:4]].tolist())
        print("pass",it,len(active),len(vectors),round(objective),round(float(vals[0]),5),flush=True)
        if new<=active and not added:break
        active.update(new)
    return best[1:]


def run(arg):
    cpu=time.process_time();wall=time.perf_counter()
    old_w=EDGE/"witness.json"
    masks,e,base,old,a,ell=fetch_base(old_w)
    idx=square_pairs(masks)
    if arg.fit:
        forms,slope=fit(e,base,idx,arg.rounds)
        arg.witness.write_text(json.dumps(dict(root_types=TYPES,edge_sha256=sha256(old_w.read_bytes()).hexdigest(),
                             unit=root_forms.UNIT,slope=slope,forms=forms),indent=2)+"\n")
    w=json.loads(arg.witness.read_bytes())
    assert (w["root_types"],w["edge_sha256"],w["unit"]) == (TYPES,sha256(old_w.read_bytes()).hexdigest(),root_forms.UNIT)
    lut=[0]*81
    for c,v in w["forms"]:
        assert type(c) is int and c>0 and len(v)==9 and all(type(z) is int for z in v)
        lut=[a+c*v[i//9]*v[i%9] for i,a in enumerate(lut)]
    assert type(w["slope"]) is int and max(map(abs,lut))<2**57
    residual=price(e,base,idx,np.array(lut,dtype=np.int64),w["slope"])
    at=int(residual.argmin());g=int(residual[at])
    X,Y,D=root_forms.independent.transfer_constants()
    factor=D*Fraction(old["volume"])/Fraction(old["norm"])
    a+=g*root_forms.UNIT;ell+=w["slope"]*root_forms.UNIT
    assert Y+32*factor*ell>0
    upper=(X-factor*a)/(Y+32*factor*ell)
    previous=Fraction(json.loads((EDGE/"replay.json").read_bytes())["upper"])
    out=dict(upper=str(upper),decimal=root_forms.independent.decimal(upper),improvement=root_forms.independent.decimal(previous-upper),
             previous=str(previous),forms=len(w["forms"]),covariance_samples_per_face=48,root_types=TYPES,
             q4_masks=len(masks),catalog_sha256=root_forms.audit.MASK_HASH,edge_base_minimum=int(base.min()),
             intercept=str(a),edge_slope=str(ell),slope=w["slope"],minimum=g,argmin=int(masks[at]),
             witness_sha256=sha256(arg.witness.read_bytes()).hexdigest(),cpu_s=time.process_time()-cpu,wall_s=time.perf_counter()-wall)
    raw=json.dumps(out,indent=2)+"\n"
    if arg.out:arg.out.write_text(raw)
    print(raw,end="")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fit",action="store_true")
    parser.add_argument("--rounds",type=int,default=14)
    parser.add_argument("--witness",type=Path,default=HERE/"witness.json")
    parser.add_argument("--out",type=Path)
    run(parser.parse_args())
