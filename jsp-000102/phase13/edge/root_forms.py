"""Uniform-root cubic positive forms on three transverse directions of a four-face."""
import argparse
import importlib.util
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations
import json
import os
from pathlib import Path
import sys
import time

os.environ["OPENBLAS_NUM_THREADS"] = "1"
HERE = Path(__file__).resolve().parent
JSP = HERE.parents[1]
PRICE = JSP/"phase12/faceprice"
FIVE = JSP/"phase12/five"
sys.path.insert(0,str(PRICE))
import audit
import numpy as np
audit_spec = importlib.util.spec_from_file_location("stage12_degree_audit", FIVE/"independent.py")
independent = importlib.util.module_from_spec(audit_spec)
audit_spec.loader.exec_module(independent)

UNIT = 1 << 56
SCALE = 10**9
GRID = 4
CLASSES = list(combinations_with_replacement(range(6), 3))
INDEX = {c:i for i,c in enumerate(CLASSES)}
FLOOR = lambda q: q.numerator // q.denominator
CEIL = lambda q: -FLOOR(-q)


def forms():
    # The last two positions supply the square, the first supplies x or 1-x.
    specs = []
    columns = []
    for root in (0, 1):
        for mark in range(1, 32):
            for first in (0, 1):
                for point in range(1, GRID):
                    col = np.zeros(112, dtype=np.int16)
                    for i, triple in enumerate(CLASSES):
                        word = [(mark >> c) & 1 for c in triple]
                        col[56*root+i] = sum(
                            (a == first) * (GRID*b-point)*(GRID*c-point)
                            for a,b,c in permutations(word))
                    if col.max() == 0 or col.min() >= 0:
                        continue
                    specs.append((root,mark,first,point))
                    columns.append(col)
    return specs,np.stack(columns,axis=1)


def physical_edges():
    return ([(u,u+1) for u in range(0,16,2)] +
            [(u,u^step) for p in (1,0) for step in (2,4,8)
             for u in range(p,16,2) if not (u & step)])


def index_table():
    lookup = np.zeros(216,dtype=np.uint8)
    for a in range(6):
        for b in range(6):
            for c in range(6):
                lookup[a+6*b+36*c] = INDEX[tuple(sorted((a,b,c)))]
    return lookup


def get_data():
    masks,facets,edges = audit.labelled_catalogue()
    prices,den = audit.orbit_prices(PRICE/"lp-witness.json")
    receipt = independent.read(PRICE/"lp-joint.json")
    assert F(receipt["norm"]) == 8*den
    A,L = map(F,(receipt["A"],receipt["L"]))
    w = independent.read(FIVE/"lp-weights.json")["limit"]
    c = list(map(int,w["coefficients"]))
    old = independent.polynomial_checks("lp-")["limit"]
    beta = F(old["certified_beta"])
    s = int(w["slope"])
    left = np.array([int(k//UNIT) for k in prices],dtype=np.int64)[facets].sum(axis=0)
    left -= CEIL(A/UNIT) + CEIL(L/UNIT)*edges.astype(np.int64)
    phy = physical_edges()
    def bit(u,v):
        return phy.index(tuple(sorted((u,v))))
    cv = np.array([CEIL(F(k,UNIT)) for k in c],dtype=np.int64)
    for v in range(16):
        star = sum(1<<bit(v,v^j) for j in (1,2,4,8))
        left -= cv[np.bitwise_count(masks & np.uint32(star))]
    flags = np.empty((32,len(masks)),dtype=np.uint8)
    lookup = index_table()
    def bits(j):
        return ((masks>>j)&1).astype(np.uint8)
    for i,(u,v) in enumerate(phy):
        code = np.zeros(len(masks),dtype=np.uint8)
        for k,j in enumerate(d for d in (1,2,4,8) if d!=(u^v)):
            cat = bits(bit(u,u^j))+bits(bit(v,v^j))+3*bits(bit(u^j,v^j))
            code += (6**k)*cat
        flags[i] = 56*bits(i) + lookup[code]
    return masks,edges,left,flags,receipt,A,L,beta,s


def fit(edges,left,flags,table):
    # Cutting planes price the entire four-face catalogue after every LP.
    sys.path.append(str(JSP/"phase9/upper/.deps"))
    from scipy.optimize import linprog
    e = edges.astype(np.float64)
    target = 32*0.59088236385
    active = set()
    by_edge = [np.flatnonzero(edges==k) for k in range(25)]
    for group in by_edge:
        active.update(group[np.argsort(left[group])[:8]].tolist())
    best = None
    start = time.perf_counter()
    for iteration in range(14):
        selected = np.array(sorted(active))
        h = np.array([np.bincount(row,minlength=112) for row in flags[:,selected].T],dtype=np.int32)
        feat = h @ table.astype(np.int32)
        eq = np.column_stack((feat, np.ones(len(h)), e[selected]-target))
        res = linprog([0.]*table.shape[1]+[-1.,0.],A_ub=eq,b_ub=left[selected]/SCALE,
                      bounds=[(0,100)]*table.shape[1]+[(None,None)]*2,method="highs")
        if not res.success:
            raise RuntimeError(res.message)
        coeff = np.rint(np.maximum(res.x[:-2],0)*SCALE).astype(np.int64)
        slope = int(round(res.x[-1]*SCALE))
        root_table = table.astype(np.int64)@coeff
        residual = minimum_array(edges,left,flags,root_table,slope)
        constant = int(residual.min())
        quality = constant + slope*target
        if best is None or quality > best[0]:
            best = (quality,coeff,slope,constant)
        delta = set()
        for group in by_edge:
            at = np.argpartition(residual[group],min(3,len(group)-1))[:4]
            delta.update(group[at].tolist())
        print("pass",iteration,"rows",len(active),"global value",quality,"nonzero",sum(coeff>0),flush=True)
        if delta<=active or time.perf_counter()-start>90:
            break
        active.update(delta)
    return best[1],best[2]


def minimum_array(edges,left,flags,root_table,slope):
    maxabs = max(abs(int(v)) for v in root_table)
    assert 32*maxabs + max(abs(int(left.min())),abs(int(left.max()))) + 32*abs(slope) < 2**62
    residual = left-slope*edges.astype(np.int64)
    for row in flags:
        residual -= root_table[row]
    return residual


def run(path,discovery=False):
    wall = time.perf_counter()
    cpu = time.process_time()
    masks,e,left,flags,base,A,L,beta,s = get_data()
    specs,tab = forms()
    if discovery:
        coeff,slope = fit(e,left,flags,tab)
        selected = [[*row,int(w)] for row,w in zip(specs,coeff,strict=True) if w]
        path.write_text(json.dumps(dict(grid=GRID,unit=UNIT,slope=slope,forms=selected),indent=2)+"\n")
    w = json.loads(path.read_bytes())
    assert (w["grid"],w["unit"]) == (GRID,UNIT)
    selected = {tuple(row[:4]):row[4] for row in w["forms"]}
    assert len(selected)==len(w["forms"]) and selected.keys()<=set(specs)
    assert all(type(k) is int and 0<k<2**42 for k in selected.values())
    coeff = [selected.get(row,0) for row in specs]
    assert sum(coeff)*6*GRID**2 < 2**60
    lut = tab.astype(np.int64)@np.array(coeff,dtype=np.int64)
    slope = int(w["slope"])
    residual = minimum_array(e,left,flags,lut,slope)
    pos = int(np.argmin(residual))
    g = int(residual[pos])
    X,Y,D = independent.transfer_constants()
    factor = D*F(base["volume"])/F(base["norm"])
    intercept = A+16*beta+g*UNIT
    ell = L+F(s,2)+slope*UNIT
    assert Y+32*factor*ell>0
    upper = (X-factor*intercept)/(Y+32*factor*ell)
    old = F(independent.read(FIVE/"independent-replay.json")["lp"]["limit"]["upper"])
    return dict(upper=str(upper),decimal=independent.decimal(upper),previous=str(old),
                improvement=independent.decimal(old-upper),q4_orbits=len(masks),edge_roots=32,
                forms=len(selected),minimum=g,argmin=int(masks[pos]),slope=slope,unit=UNIT,
                integer_intercept=str(intercept),integer_slope=str(ell),cpu_s=time.process_time()-cpu,
                wall_s=time.perf_counter()-wall)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--fit",action="store_true")
    p.add_argument("--witness",type=Path,default=HERE/"witness.json")
    p.add_argument("--out",type=Path)
    args=p.parse_args()
    result=run(args.witness,args.fit)
    serial=json.dumps(result,indent=2)+"\n"
    if args.out: args.out.write_text(serial)
    print(serial,flush=True)
