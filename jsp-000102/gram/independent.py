"""Independent three-cube certificate checker. Uses no flag metadata or geometry tables."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations
from math import lcm
from pathlib import Path
from struct import iter_unpack
import argparse
import json
import time


HERE=Path(__file__).resolve().parent
SRC=HERE.parent/"rounding"/"source"


def edges(n):
    return [(x,x+(1<<a)) for a in range(n) for x in range(1<<n) if not x>>a&1]


def read_embedding(dimension, origin, axes, ambient_edges):
    # Decode a graph in the coordinate system starting at an actual vertex.
    vertices=[]
    for v in range(1<<dimension):
        image=origin
        for a,axis in enumerate(axes):
            if v>>a&1:
                image^=1<<axis
        vertices.append(image)
    return [ambient_edges.index(tuple(sorted((vertices[x],vertices[y]))))
            for x,y in edges(dimension)]


def read_bits(mask,indices):
    return sum(((mask>>j)&1)<<k for k,j in enumerate(indices))


def lookups():
    e2,e3=edges(2),edges(3)
    square_sym=[read_embedding(2,v,ab,e2) for v in range(4) for ab in permutations(range(2))]
    root_classes=[min(read_bits(h,s) for s in square_sym) for h in range(16)]
    roots=sorted(set(root_classes[:-1]))
    sym_counts=[sum(read_bits(root,s)==root for s in square_sym) for root in roots]
    root_bits=[e3.index(edge) for edge in e2]
    square_faces=set()
    view=[]
    for origin in range(8):
        for axes in permutations(range(3)):
            embedding=read_embedding(3,origin,axes,e3)
            square_faces.add(sum(1<<embedding[j] for j in root_bits))
            # Fast mask pullback, split the source edge set into three nibbles.
            view.append([[read_bits(v<<(4*chunk),embedding) for v in range(16)] for chunk in range(3)])
    assert len(square_faces)==6
    # Independent C4 test: any two vertices with two common neighbours form C4.
    legal=[]
    for h in range(4096):
        neighbors=[0]*8
        for i,(x,y) in enumerate(e3):
            if h>>i&1:
                neighbors[x]|=1<<y
                neighbors[y]|=1<<x
        valid=all((neighbors[i]&neighbors[j]).bit_count()<=1 for i in range(8) for j in range(i))
        assert valid==all(s&h!=s for s in square_faces)
        if valid:
            legal.append(h)
    assert len(legal)==2902

    # A face flag fixes all four base labels. Catalogue ordering is by the
    # integer of the complete twelve-edge mask within each canonical root.
    root_extension=[[] for _ in roots]
    for h in legal:
        code=read_bits(h,root_bits)
        if code in roots:
            root_extension[roots.index(code)].append(h)
    face_class={h:(i,j) for i,row in enumerate(root_extension) for j,h in enumerate(row)}
    # A vertex flag fixes the bottom corner and may interchange its two axes.
    unrooted_sw=read_embedding(2,0,(1,0),e2)
    canon_v={h:min(h,read_bits(h,unrooted_sw)) for h in range(15)}
    vclass=sorted(set(canon_v.values()))
    flags={}
    def edge_id(origin,i):
        other=origin^(1<<i)
        return e3.index(tuple(sorted((origin,other))))
    for h in legal:
        root=read_bits(h,root_bits)
        v=vclass.index(canon_v[root])
        b=h>>edge_id(0,0)&1
        a=[read_bits(h,[edge_id(0,j),edge_id(1,j),edge_id(1<<j,0)]) for j in (1,2)]
        assert not(b and 7 in a)
        flags[h]=(face_class.get(h),v,b,*a)
    dimensions=[len(v) for v in root_extension]+[len(vclass)]
    assert dimensions==[240,212,187,190,170,9]
    return legal, view, flags, sym_counts, dimensions


def scores(legal,views,flags,syms,dims,data,w,weight_unit):
    if isinstance(data,dict):
        y,z=data["tangent"],data["edge_vectors"]
    else:
        y,z=data,[[],[]]
    assert len(y)==6 and len(z)==2 and all(len(rows)==3 for rows in y)
    assert all(len(vec)==8 and all(type(v) is int for v in vec) for group in z for vec in group)
    # Norm identity ||row||²-||row-y||² avoids relying on the dot-product implementation.
    unary=[[0]*n for n in dims]
    hashes=json.loads((SRC.parent/"SOURCE_SHA256.json").read_bytes())
    for j,tag in enumerate(("","-first","-second")):
        name="factors"+tag+".bin"
        raw=(SRC/name).read_bytes()
        assert sha256(raw).hexdigest()==hashes[name]
        ints=iter_unpack("<q",raw)
        for t,num in enumerate(dims):
            v=y[t][j]
            assert len(v)==num and all(type(c) is int for c in v)
            for row in range(num):
                val=0
                for coef in v:
                    b=next(ints)[0]
                    val+=b*b-(b-coef)*(b-coef)
                unary[t][row]+=w[j]*val
        assert next(ints,None) is None
    local={}
    for h,(frame,vertex,bit,left,right) in flags.items():
        s=unary[-1][vertex]
        if frame is not None:
            t,i=frame
            s+=unary[t][i]*(8//syms[t])
        s-=weight_unit*sum(v[left]*v[right] for v in z[bit])
        local[h]=s
    classes={}
    group_sizes=Counter()
    mins={}
    for h in legal:
        im=[t[0][h&15]|t[1][(h>>4)&15]|t[2][h>>8] for t in views]
        rep=min(im)
        group_sizes[rep]+=1
        s=sum(local[i] for i in im)
        assert rep not in classes or classes[rep]==s
        classes[rep]=s
        e=h.bit_count()
        if e not in mins or s<mins[e]:
            mins[e]=s
    assert len(classes)==99 and sum(group_sizes.values())==2902
    return mins,classes


def bound(mins,D,U):
    # Construct the lower convex hull, instead of searching feasible dual lines.
    hull=[]
    for x,y in sorted(mins.items()):
        while len(hull)>=2:
            (i,a),(j,b)=hull[-2:]
            if (y-b)*(j-i)>(b-a)*(x-j):
                break
            hull.pop()
        hull.append((x,y))
    candidates=[]
    for (i,x),(j,y) in zip(hull,hull[1:]):
        b=F(y-x,j-i)
        a=x-i*b
        assert all(v>=a+e*b for e,v in mins.items())
        if D+12*b>0:
            candidates.append(((D*U-a)/(D+12*b),(i,j),a,b))
    return min(candidates)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("witness",type=Path)
    args=ap.parse_args()
    clock,cpu=time.perf_counter(),time.process_time()
    filename=args.witness if args.witness.is_absolute() else HERE/args.witness
    wr=filename.read_bytes()
    cert=json.loads(wr)
    receipt=json.loads((SRC/"receipt.json").read_bytes())
    a,b,c=(F(receipt[field+"_m"],receipt[field+"_d"]) for field in ("first","second","top"))
    weights=((1-a)*(1-b*c),a*(1-b*c),b*c)
    W=lcm(*(w.denominator for w in weights))
    assert sum(weights)==1
    U=F(receipt["upper7"],1680*(1<<46))
    assert U==F(receipt["upper_fraction"])
    r=scores(*lookups(),cert,[int(W*w) for w in weights],W)
    D=48*W*(1<<62)
    (q,support,intercept,slope)=bound(r[0],D,U)
    report=dict(witness=filename.name,sha256=sha256(wr).hexdigest(),masks=4096,allowed=2902,orbits=99,
                denominator=str(D),score_minima={k:str(v) for k,v in sorted(r[0].items())},
                support=support,intercept=str(intercept),slope=str(slope),upper=str(q),
                gain=str(U-q),decimal=float(q),cpu_seconds=time.process_time()-cpu,
                wall_seconds=time.perf_counter()-clock)
    if filename.name=="witness.json":
        previous=json.loads((HERE/"three-replay.json").read_bytes())
        assert F(previous["upper"])==q and previous["score_by_representative"]=={str(k):str(v) for k,v in r[1].items()}
        report["every_orbit_score_matches_primary"]=True
    if filename.name=="edge-witness.json":
        previous=json.loads((HERE/"edge-replay.json").read_bytes())
        assert q==F(previous["upper"])
        assert {str(k):str(v) for k,v in r[0].items()}==previous["minimum_by_edge_count"]
        report["every_edge_count_minimum_matches_primary"]=True
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()