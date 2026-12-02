"""Replay the COP tangent two ways, including direct geometry on labelled Q3."""
import json
from decimal import Decimal,localcontext
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
import sys
import time
from critical import HERE,SOURCE,terms,signed
sys.path.insert(0,str(HERE.parent))
import independent as direct
from verify import charge,calibrate
from gram_features import histogram_rows,weights
from edge_flags import edge_pairs


def dec(v):
    with localcontext() as ctx:
        ctx.prec=50
        return str(Decimal(v.numerator)/Decimal(v.denominator))


def vectors(g,wit,dims):
    assert len(g)==len(wit)==35
    local=[[0]*d for d in dims]
    for graph,w in zip(g,wit):
        t,ids,scale,adj=graph
        S=w["S"]; a=w["y"]
        assert len(S)==len(set(S)) and all(type(i) is int and 0<=i<len(ids) for i in S)
        assert type(a) is int and a>=0
        vals=signed(graph,S)
        for i in range(dims[t]):
            local[t][i]+=2*a*vals.get(i,0)-a*a
    return local


def check():
    wall,cpu=time.perf_counter(),time.process_time()
    raw=(HERE/"witness.json").read_bytes()
    w=json.loads(raw)
    weight=weights()
    W=lcm(*(x.denominator for x in weight))
    U=F(json.loads((SOURCE.parent/"receipt.json").read_bytes())["upper_fraction"])
    old=F(json.loads((HERE.parent/"edge-replay.json").read_bytes())["upper"])
    oracle=json.loads((SOURCE.parent.parent/"SOURCE_SHA256.json").read_bytes())
    assert sha256(SOURCE.read_bytes()).hexdigest()==oracle["cop_terms_general.txt"]
    masks,view,flags,sym,dims=direct.lookups()
    g=terms()
    local=vectors(g,w["cop"],dims)
    mins,unary=direct.scores(masks,view,flags,sym,dims,w,[int(W*v) for v in weight],W)
    denom=48*W*2**62
    without=direct.bound(mins,denom,U)[0]
    per={}
    for h,(face,vert,*rest) in flags.items():
        val=local[5][vert]
        if face is not None:
            t,i=face
            val+=8//sym[t]*local[t][i]
        per[h]=val*W
    direct_scores={}
    for h in masks:
        ims=[v[0][h&15]|v[1][(h>>4)&15]|v[2][h>>8] for v in view]
        rep=min(ims)
        score=unary[rep]+sum(per[m] for m in ims)
        assert rep not in direct_scores or score==direct_scores[rep]
        direct_scores[rep]=score

    # Independent grouped route: orbits and histogram approach from gram/, and
    # sum each COP term separately using its independent set and open neighbourhood.
    grouped,den=charge(w["tangent"])
    assert den==denom
    for (rep,hist),(rep2,eh) in zip(histogram_rows(),edge_pairs()):
        assert rep==rep2
        e_rows=w["edge_vectors"]
        grouped[rep]-=W*sum(cnt*z[i]*z[j] for (b,i,j),cnt in eh.items() for z in e_rows[b])
        for (t,ids,sc,adj),term in zip(g,w["cop"]):
            s=set(term["S"]); nb={j for i in s for j in adj[i]};y=term["y"]
            assert s.isdisjoint(nb)
            for flag,cnt in hist[t].items():
                u=0
                if flag in ids:
                    idx=ids.index(flag)
                    u=sc[idx] if idx in s else -sc[idx] if idx in nb else 0
                grouped[rep]+=cnt*W*(2*y*u-y*y)
    assert grouped==direct_scores and len(direct_scores)==99
    minima={e:min(v for h,v in direct_scores.items() if h.bit_count()==e) for e in range(10)}
    q,touch,A,B=direct.bound(minima,denom,U)
    assert q==calibrate(minima,denom,U,12)[0]
    assert q<old
    result=dict(upper=str(q),decimal=dec(q),gain_vs_published=dec(U-q),
                previous_edge_upper=str(old),gain_vs_edge=dec(old-q),
                same_witness_without_COP_upper=str(without),effect_of_COP_at_same_witness=dec(without-q),
                source_sha256=sha256(SOURCE.read_bytes()).hexdigest(),witness_sha256=sha256(raw).hexdigest(),
                used_COP_tangents=sum(v["y"]>0 for v in w["cop"]),legal_masks=len(masks),
                matched_orbits=len(direct_scores),denominator=str(denom),support=touch,intercept=str(A),
                slope=str(B),minimum_by_edge_count={str(k):str(v) for k,v in minima.items()},
                cpu_seconds=time.process_time()-cpu,wall_seconds=time.perf_counter()-wall)
    print(json.dumps(result,indent=2))


if __name__=="__main__":check()