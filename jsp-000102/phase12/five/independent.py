"""Independent degree-law and integer Sturm verification for the two Q4 witnesses."""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb
import os
from pathlib import Path
import sys
import time
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
JSP = HERE.parents[1]
PRICE = HERE.parent/"faceprice"


def read(path):
    return json.loads(path.read_bytes())


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b):
    a = a.copy()
    while len(a) >= len(b):
        n = len(a)-len(b)
        factor = F(a[-1], b[-1])
        for i, c in enumerate(b):
            a[i+n] -= factor*c
        trim(a)
    return a


def evaluate(poly, x):
    value = 0
    for c in reversed(poly):
        value = value*x+c
    return value


def sturm_signs(poly, beta):
    """Exact endpoint signs, in decreasing degree along the signed remainder chain."""
    p = poly.copy()
    p[0] -= beta
    chain = [p, [i*p[i] for i in range(1,len(p))]]
    while chain[-1]:
        r = remainder(chain[-2],chain[-1])
        chain.append([-v for v in r])
    def signs(x):
        return "".join("+" if v>0 else "-" if v<0 else "0"
                       for row in chain[:-1] for v in [evaluate(row,x)])
    return signs(0),signs(1)


def strict_minorant(poly, beta):
    """Sturm's theorem on (0,1), with strictly positive endpoint checks."""
    left,right=sturm_signs(poly,beta)
    if left[0]!="+" or right[0]!="+":
        return False
    def variations(signs):
        s=signs.replace("0","")
        return sum(u!=v for u,v in zip(s,s[1:]))
    return variations(left)==variations(right)


def power_coefficients(c, slope):
    # Expand each of the 16 outcome words separately in powers of x.
    poly = [0]*5
    for word in product((0,1),repeat=4):
        k = sum(word)
        for j in range(5-k):
            poly[k+j] += c[k]*(-1)**j*comb(4-k,j)
    poly[1] -= slope
    return poly


def integer_floor(poly, initial):
    assert strict_minorant(poly,initial)
    lo = initial.__floor__()
    hi = min(evaluate(poly,F(i,32)) for i in range(33)).__ceil__()
    while hi-lo>1:
        mid = (hi+lo)//2
        if strict_minorant(poly,mid):
            lo = mid
        else:
            hi = mid
    assert strict_minorant(poly,lo) and not strict_minorant(poly,lo+1)
    return lo


def decimal(q):
    with localcontext() as ctx:
        ctx.prec = 55
        return str(Decimal(q.numerator)/Decimal(q.denominator))


def transfer_constants():
    with ZipFile(JSP/"phase11/latest/.cache/asymptotic-certificate.zip") as z:
        local = json.loads(z.read("local.json"))
        B = int(json.loads(z.read("transfer.json"))["floor_used"])
    assert B==local["T"]
    S = 2**46
    D = 1680*S
    t = F(read(JSP/"phase11/frontier8/round-five.json")["slope"])
    I = read(JSP/"phase11/latest/.cache/asymptotic/delta.json")["inter"]
    # Delta's incidence refinement lowers the earlier local intercept.
    assert I<=int(local["inter"])
    return B+t*F(I,32*S), D-t*local["slope"], D


def polynomial_checks(prefix):
    d = read(HERE/(prefix+"small.json"))
    root = read(PRICE/(prefix+"joint.json"))
    weights = read(HERE/(prefix+"weights.json"))
    claimed = read(HERE/(prefix+"replay.json"))
    witness = PRICE/(prefix+"witness.json")
    assert weights["witness_sha256"]==d["witness_sha256"]==root["witness_sha256"]==sha256(witness.read_bytes()).hexdigest()
    assert claimed["scan_sha256"]==sha256((HERE/(prefix+"small.json")).read_bytes()).hexdigest()
    A,L,N=map(F,(d["support_A"],d["support_L"],d["norm"]))
    assert (A,L,N)==tuple(F(root[k]) for k in ("A","L","norm"))
    scale = d["numerator_scale"]
    X,Y,D = transfer_constants()
    V = F(root["volume"])
    gain = D*V/N
    Y32 = Y+32*gain*L
    assert Y32>0 and (X-gain*A)/Y32==F(root["upper"])
    result = {}
    for kind in ("five","limit"):
        c = list(map(int,weights[kind]["coefficients"]))
        s = int(weights[kind]["slope"])
        gap = min(int(g)-sum(v*z for v,z in zip(c,(n0,n1,n2,n3,n4)))
                  for n0,n1,n2,n3,n4,g in d["degree_profile_minima"])
        rec = claimed[kind]
        assert gap==int(rec["raw_affine_minimum_slack"])
        poly = power_coefficients(c,s)
        beta = F(rec["degree_constant_lower"])
        if kind=="five":
            # Drop one uniformly chosen coordinate from each physical five-bit word.
            sub = list(combinations(range(5),4))
            minimum = min(F(sum(c[sum(w[i] for i in t)] for t in sub)-s*sum(w),5)
                          for w in product((0,1),repeat=5))
            assert minimum==beta
        else:
            minimum = F(integer_floor(poly,beta))
        def bound(b):
            # Directly clear E[e(Q4)]=32p and E[outer normalized degree]=p.
            left = Y + gain*(32*L + F(16*s,scale))
            right = X - gain*(A+F(gap+16*b,scale))
            assert left>0
            return right/left
        assert bound(beta)==F(rec["upper"])
        q = bound(minimum)
        result[kind] = dict(original_beta=str(beta),certified_beta=str(minimum),
                            coefficients_in_power_basis=list(map(str,poly)),gap=str(gap),
                            reported_upper=rec["upper"],upper=str(q),decimal=decimal(q),
                            gain_over_reported=decimal(F(rec["upper"])-q))
        if kind=="limit":
            result[kind]["sturm_at_beta_and_next_integer"] = [
                sturm_signs(poly,minimum),sturm_signs(poly,minimum+1)]
    return result


def degree_law():
    # Full distribution over four-element subsets of directions versus the
    # ordered-with-replacement model. Variation is bounded by their coupling.
    checked = 0
    for n in range(4,18):
        for d in range(n+1):
            hyper = [F(comb(d,j)*comb(n-d,4-j),comb(n,4)) for j in range(5)]
            x = F(d,n)
            binomial = [comb(4,j)*x**j*(1-x)**(4-j) for j in range(5)]
            assert sum(hyper)==sum(binomial)==1
            assert sum(j*p for j,p in enumerate(hyper))==4*x
            assert sum(abs(a-b) for a,b in zip(hyper,binomial))/2 <= 1-F(24*comb(n,4),n**4)
            checked+=1
    return checked


def rescan():
    os.environ["OPENBLAS_NUM_THREADS"]="1"
    sys.path.insert(0,str(PRICE))
    import audit
    import numpy as np

    masks,faces,edge_count = audit.labelled_catalogue()
    # Star masks use actual cube incidences, independently of scan.py's integer keys.
    edges = [(v,v^1) for v in range(16) if not v&1]
    for parity in [1,0]:
        for step in (2,4,8):
            edges.extend((v,v^step) for v in range(16) if v%2==parity and not v&step)
    assert len(set(edges))==32
    keys=np.zeros(len(masks),dtype=np.uint32)
    twice_e=np.zeros(len(masks),dtype=np.uint8)
    powers=np.array([17**j for j in range(5)],dtype=np.uint32)
    for v in range(16):
        star=sum(2**i for i,e in enumerate(edges) if v in e)
        assert star.bit_count()==4
        degrees=np.bitwise_count(masks & np.uint32(star))
        keys+=powers[degrees]
        twice_e+=degrees
    assert np.all(twice_e==2*edge_count)
    unique,inverse=np.unique(keys,return_inverse=True)
    histograms=[tuple(int(v)//(17**j)%17 for j in range(5)) for v in unique]
    assert all(sum(h)==16 for h in histograms)
    assert len(set(histograms))==len(unique)==828
    prefixes={"lp":"lp-", "default":""}
    result={}
    for name,p in prefixes.items():
        doc=read(HERE/(p+"small.json"))
        scores,den=audit.orbit_prices(PRICE/(p+"witness.json"))
        assert 8*den==int(doc["norm"])
        base=1<<55
        hi,lo=zip(*(divmod(v,base) for v in scores))
        assert max(map(abs,hi))*8+8 < 1<<63 and 8*base<1<<63
        lsum=np.array(lo,dtype=np.int64)[faces].sum(axis=0)
        hsum=np.array(hi,dtype=np.int64)[faces].sum(axis=0)+lsum//base
        lsum%=base
        nh=len(unique)
        mh=np.full(nh,np.iinfo(np.int64).max,dtype=np.int64)
        np.minimum.at(mh,inverse,hsum)
        ml=np.full(nh,base,dtype=np.int64)
        chosen=hsum==mh[inverse]
        np.minimum.at(ml,inverse[chosen],lsum[chosen])
        assert np.all(ml<base)
        A,L,scale=F(doc["support_A"]),F(doc["support_L"]),doc["numerator_scale"]
        reconstructed={}
        for i,h in enumerate(histograms):
            e2=sum(j*c for j,c in enumerate(h))
            assert e2%2==0
            raw=int(mh[i])*base+int(ml[i])
            reconstructed[h]=scale*(raw-A-L*(e2//2))
        reference={tuple(row[:5]):int(row[5]) for row in doc["degree_profile_minima"]}
        assert len(reference)==len(doc["degree_profile_minima"]) and reconstructed==reference
        result[name]=dict(equal_histogram_minima=nh,catalogue_masks=len(masks),
                          catalogue_sha256=audit.MASK_HASH,unit=str(8*den))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--scan",action="store_true",help="rebuild all 828 four-cube profile minima for both witnesses")
    opt = parser.parse_args()
    cpu,wall = time.process_time(),time.perf_counter()
    doc = {name:polynomial_checks(prefix) for name,prefix in [("lp","lp-"),("default","")]}
    doc["finite_hypergeometric_checks"]=degree_law()
    if opt.scan:
        doc["catalogue_recheck"]=rescan()
    doc.update(cpu_s=time.process_time()-cpu,wall_s=time.perf_counter()-wall)
    s=json.dumps(doc,indent=2)+"\n"
    if opt.out:
        opt.out.write_text(s,encoding="utf8")
    print(s,end="")


if __name__=="__main__":
    main()
