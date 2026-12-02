"""Three-face lower payoffs for completed squares of rooted flag means."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
JSP=HERE.parents[1]
sys.path.insert(0,str(JSP/"gram"))
from gram_features import cube_orbits

TYPES=(0,1,3,4,5,6,7,12,13)
UNIT=1<<56
GRID=1<<16
read=lambda path:json.loads(path.read_bytes())


def source_forms():
    w=read(JSP/"phase13/structure/joint.json")
    assert not w["simple"] and len(w["cubic"])==59 and len(w["vertex"])==8
    return w["cubic"],w["vertex"]


def counts(mask):
    physical=[(u,u^(1<<i)) for i in range(3) for u in range(8) if not u>>i&1]
    selected={edge for i,edge in enumerate(physical) if mask>>i&1}
    def bit(x,step):
        return int(tuple(sorted((x,x^step))) in selected)
    edge=Counter();vertex=Counter()
    for u in range(8):
        for i in (1,2,4):
            b=bit(u,i)
            a,z=[bit(u,j)+2*bit(u^i,j)+4*bit(u^j,i) for j in (1,2,4) if j!=i]
            edge[b,a,z]+=1;edge[b,z,a]+=1
        for i,j in combinations((1,2,4),2):
            pair=[bit(u,a)+2*bit(u,b)+4*bit(u^b,a)+8*bit(u^a,b) for a,b in ((i,j),(j,i))]
            vertex[TYPES.index(min(pair))]+=1
    assert sum(edge.values())==48 and sum(vertex.values())==24
    return edge,vertex


def tables():
    cubic,vertex=source_forms()
    first=[];mass=[];multipliers=[r[-1] for r in cubic]+[w for w,_ in vertex]
    for mask,_ in cube_orbits():
        ec,vc=counts(mask)
        J=[];K=[]
        for b,a,*rest in cubic:
            z=rest[:-1];h=[ec[b,a,v] for v in range(8)]
            J.append(4*sum(x*y for x,y in zip(h,z,strict=True)));K.append(4*sum(h))
        for _,z in vertex:
            J.append(sum(vc[i]*t for i,t in enumerate(z)));K.append(24)
        first.append(J);mass.append(K)
    return first,mass,multipliers


def increments(witness):
    J,K,weights=tables()
    assert witness["grid"]==GRID
    centres=witness["centres"]
    assert len(centres)==len(weights) and all(type(v) is int and abs(v)<=128*GRID for v in centres)
    assert UNIT%(4*GRID**2)==0
    coeff=UNIT//(4*GRID**2)
    return [coeff*sum(w*(2*GRID*a*s-b*s*s) for a,b,w,s in zip(j,k,weights,centres,strict=True))
            for j,k in zip(J,K,strict=True)]
