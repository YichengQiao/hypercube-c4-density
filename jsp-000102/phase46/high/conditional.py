"""Conditional lower prices of a four-face given any one three-facet."""
from pathlib import Path
from itertools import combinations,permutations
import json,sys
H=Path(__file__).resolve().parent;J=H.parents[1]
read=lambda p:json.loads(p.read_bytes())
def edges(n):
    return [(v,v^(1<<i)) for i in range(n) for v in range(1<<n) if not v&(1<<i)]
def data():
    e3=edges(3);e4=[(u,u+1) for u in range(0,16,2)]+[(2*u+s,2*v+s) for s in (1,0) for u,v in e3]
    eid={e:i for i,e in enumerate(e3)};canon={}
    perms=[]
    for p in permutations(range(3)):
        for t in range(8):
            verts=[t^sum((1<<a) for j,a in enumerate(p) if (x>>j)&1) for x in range(8)]
            perms.append([eid[tuple(sorted((verts[a],verts[b])))] for a,b in e3])
    for w in range(4096):
        if w in canon:continue
        images={sum(((w>>j)&1)<<k for j,k in enumerate(p)) for p in perms}
        assert w==min(images)
        canon.update({m:w for m in images})
    cheap=read(J/'phase16/lift/cheap.json')['rows']
    cutoff=cheap[-1][0];least={c:cutoff for c in canon.values()}
    for i in range(4):
        for s in range(2):
            pts=[v for v in range(16) if (v>>i)&1==s]
            pull=[e4.index((pts[a],pts[b])) for a,b in e3]
            for raw,w in cheap:
                word=sum(((w>>j)&1)<<k for k,j in enumerate(pull))
                c=canon[word];least[c]=min(least[c],raw)
    return {w:least[c] for w,c in canon.items()}
def nearroots(active):
    local=data();e3=edges(3);E={ab:i for i,ab in enumerate(edges(7))}
    vals=[];normals=[]
    for dirs in combinations(range(7),3):
        rest=[i for i in range(7) if i not in dirs]
        for root in range(128):
            if any(root>>i&1 for i in dirs):continue
            pts=[root|sum(1<<i for j,i in enumerate(dirs) if x>>j&1) for x in range(8)]
            vals.append([E[pts[a],pts[b]] for a,b in e3])
            normals.append(sum(1<<(2*i+((root>>i)&1)) for i in rest))
    assert len(set(normals))==560
    charged=[[local[sum(((int(h,16)>>p)&1)<<j for j,p in enumerate(f))] for f in vals] for h,_,_ in active]
    return normals,charged
