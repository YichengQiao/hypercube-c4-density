"""Separate edge-root cubic moment matrices, then check their integer rank-one factors."""
import argparse
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
import json
import math
from pathlib import Path
import sys
import time
import root_forms as simple
from root_forms import np, HERE, JSP, PRICE, FIVE, UNIT, SCALE, independent

TRIPLES = list(combinations_with_replacement(range(8),3))
TID = {t:i for i,t in enumerate(TRIPLES)}
SWAP = [(i>>1&1) + 2*(i&1) + (i&4) for i in range(8)]
REVERSE = np.array([TID[tuple(sorted(SWAP[i] for i in t))] for t in TRIPLES])
PER_ROOT = len(TRIPLES)


def oriented_codes(masks):
    phy = simple.physical_edges()
    def bit(u,v):
        return phy.index(tuple(sorted((u,v))))
    def flag(j):
        return ((masks>>j)&1).astype(np.uint16)
    lookup = np.array([TID[tuple(sorted((i&7,(i>>3)&7,i>>6)))] for i in range(512)],dtype=np.uint8)
    out = np.empty((32,len(masks)),dtype=np.uint8)
    for i,(u,v) in enumerate(phy):
        packed = np.zeros(len(masks),dtype=np.uint16)
        for k,j in enumerate(d for d in (1,2,4,8) if d!=(u^v)):
            letter = flag(bit(u,u^j)) + 2*flag(bit(v,v^j)) + 4*flag(bit(u^j,v^j))
            packed |= letter << (3*k)
        out[i] = PER_ROOT*flag(i) + lookup[packed]
    return out


def core_matrices():
    # An entry is the signed count of ordered markings with first letter a.
    m = np.zeros((PER_ROOT,8,8,8),dtype=np.int16)
    for idx,t in enumerate(TRIPLES):
        for k in range(3):
            b,c = t[(k+1)%3],t[(k+2)%3]
            m[idx,t[k],b,c] += 1
            m[idx,t[k],c,b] += 1
    return m + m[REVERSE]


def column(m,key):
    b,a,*z = key
    z = np.array(z,dtype=np.int32)
    v = (m[:,a]@z)@z
    out = np.zeros(2*PER_ROOT,dtype=np.int32)
    out[b*PER_ROOT:(b+1)*PER_ROOT] = v
    return out


def data():
    masks,e,left,small_flags,base,A,L,beta,s = simple.get_data()
    sw = independent.read(HERE/"witness.json")
    specs,table = simple.forms()
    lookup = {tuple(r[:4]):r[4] for r in sw["forms"]}
    cost = table.astype(np.int64) @ np.array([lookup.get(k,0) for k in specs],dtype=np.int64)
    left = simple.minimum_array(e,left,small_flags,cost,sw["slope"])
    del small_flags
    orient = oriented_codes(masks)
    return masks,e,left,orient,base,A,L,beta,s,sw["slope"]


def new_keys(m,mass,keys):
    proposals = []
    for root in (0,1):
        matrices = np.tensordot(mass[root*PER_ROOT:(root+1)*PER_ROOT],m,axes=1)
        for a,mat in enumerate(matrices):
            val,vec = np.linalg.eigh(mat)
            for lam,z in zip(val,vec.T):
                if lam > -1e-8: continue
                q = np.rint(12*z/max(abs(z))).astype(int).tolist()
                q = [v//math.gcd(*q) for v in q]
                if next(v for v in q if v)!=abs(next(v for v in q if v)): q = [-v for v in q]
                k = (root,a,*q)
                if k not in keys and np.dot(q,mat@q) < -1e-6:
                    proposals.append((lam,k))
    return [k for _,k in sorted(proposals)[:18]]


def fit(e,left,flags,m,wall_limit):
    sys.path.append(str(JSP/"phase9/upper/.deps"))
    from scipy.optimize import linprog
    target = 32*.59088236385
    groups = [np.flatnonzero(e==i) for i in range(25)]
    active = set()
    for g in groups:
        active.update(g[np.argsort(left[g])[:10]].tolist())
    keys = set()
    for b in (0,1):
        for a in range(8):
            for i,j in combinations(range(8),2):
                z = [0]*8;z[i]=1;z[j]=-1;keys.add((b,a,*z))
    best = (float(left.min()),[],0)
    start = time.perf_counter()
    for it in range(25):
        chosen = np.array(sorted(active))
        hist = np.array([np.bincount(row,minlength=2*PER_ROOT) for row in flags[:,chosen].T])
        ordered = sorted(keys)
        table = np.stack([column(m,k) for k in ordered],axis=1)
        coords = hist @ table
        eq = np.column_stack((coords,np.ones(len(chosen)),e[chosen]-target))
        res = linprog([0.]*len(ordered)+[-1.,0.],A_ub=eq,b_ub=left[chosen]/SCALE,
                      bounds=[(0,30)]*len(ordered)+[(None,None)]*2,method="highs")
        assert res.success
        weights = np.rint(res.x[:-2].clip(min=0)*SCALE).astype(np.int64)
        slope = int(round(res.x[-1]*SCALE))
        residual = simple.minimum_array(e,left,flags,table.astype(np.int64)@weights,slope)
        g = int(residual.min());quality = g+slope*target
        if quality>best[0]:
            best = (quality,[list(k)+[int(w)] for k,w in zip(ordered,weights) if w],slope)
        new = set()
        for group in groups:
            at = np.argpartition(residual[group],min(3,len(group)-1))[:4]
            new.update(group[at].tolist())
        proposed = new_keys(m,np.maximum(-res.ineqlin.marginals,0) @ hist,keys)
        print(it,len(active),len(keys),round(quality),round(best[0]),len(proposed),flush=True)
        if (not proposed and new<=active) or time.perf_counter()-start>wall_limit: break
        active.update(new);keys.update(proposed)
    return dict(base="witness.json",slope=best[2],factors=best[1])


def check(w,loaded,m):
    masks,e,left,flags,base,A,L,beta,s,old_slope = loaded
    accumulated = [0]*(2*PER_ROOT)
    for b,a,*tail in w["factors"]:
        *z,weight = tail
        assert b in (0,1) and a in range(8) and len(z)==8
        assert all(type(k) is int and abs(k)<=128 for k in z)
        assert type(weight) is int and 0<weight<2**46
        for i,k in enumerate(column(m,(b,a,*z))):
            accumulated[i]+=int(k)*weight
    assert max(map(abs,accumulated)) < 2**55
    residual = simple.minimum_array(e,left,flags,np.array(accumulated,dtype=np.int64),w["slope"])
    at = int(np.argmin(residual));g=int(residual[at])
    X,Y,D = independent.transfer_constants()
    factor = D*F(base["volume"])/F(base["norm"])
    C = A+16*beta+UNIT*g
    ell = L+F(s,2)+UNIT*(w["slope"]+old_slope)
    assert Y+32*factor*ell>0
    u = (X-factor*C)/(Y+32*factor*ell)
    old = F(independent.read(FIVE/"independent-replay.json")["lp"]["limit"]["upper"])
    return dict(upper=str(u),decimal=independent.decimal(u),improvement_from_stage12=independent.decimal(old-u),
                factors=len(w["factors"]),minimum=g,argmin=int(masks[at]),slope=w["slope"],
                integer_intercept=str(C),integer_slope=str(ell),catalogue=len(masks))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--fit",action="store_true");p.add_argument("--limit",type=int,default=42)
    p.add_argument("--witness",type=Path,default=HERE/"cubic-witness.json");p.add_argument("--out",type=Path)
    args=p.parse_args();wall=time.perf_counter();cpu=time.process_time()
    d=data();mat=core_matrices()
    if args.fit:
        wit=fit(d[1],d[2],d[3],mat,args.limit)
        args.witness.write_text(json.dumps(wit,indent=2)+"\n")
    result=check(independent.read(args.witness),d,mat)
    result.update(cpu_s=time.process_time()-cpu,wall_s=time.perf_counter()-wall)
    if args.out: args.out.write_text(json.dumps(result,indent=2)+"\n")
    print(result,flush=True)
