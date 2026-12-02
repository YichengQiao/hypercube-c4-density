"""Distribution of canonically labelled square flags of an unlabelled 3-cube."""
from fractions import Fraction
from itertools import permutations
from collections import Counter
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent/"rounding/source"
GEOMETRY = HERE.parent/"baseline/source/research_asymptotic_20261031/vendor/data"


def weights():
    data=json.loads((SOURCE/"receipt.json").read_bytes())
    a,b,c=(Fraction(data[key+"_m"],data[key+"_d"]) for key in ("first","second","top"))
    return [(1-a)*(1-b*c),a*(1-b*c),b*c]


def cube_orbits():
    edges=[(x,x^(1<<axis)) for axis in range(3) for x in range(8) if not x>>axis&1]
    index={e:i for i,e in enumerate(edges)}
    faces=[]
    for i in range(3):
        for j in range(i):
            for x in range(8):
                a,b=1<<i,1<<j
                if x&(a|b): continue
                faces.append(sum(1<<index[e] for e in
                                 [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)]))
    transforms=[]
    for perm in permutations(range(3)):
        for flip in range(8):
            vertices=[flip ^ sum(((v>>j)&1)<<perm[j] for j in range(3)) for v in range(8)]
            transforms.append([1<<index[tuple(sorted((vertices[x],vertices[y])))] for x,y in edges])
    covered=set()
    out=[]
    for h in range(4096):
        if h in covered or any(h&s==s for s in faces): continue
        images=[sum(col[j] for j in range(12) if h>>j&1) for col in transforms]
        covered.update(images)
        assert h==min(images)
        out.append((h,images))
    assert len(out)==99 and len(covered)==2902
    return out


def histogram_rows():
    meta=json.loads((GEOMETRY/"flag_metadata.json").read_bytes())
    flag_type=(GEOMETRY/"flag_type.bin").read_bytes()
    flag_id=(GEOMETRY/"flag_id.bin").read_bytes()
    vertex_flag=(GEOMETRY/"vertex_flag.bin").read_bytes()
    rows=[]
    for h,images in cube_orbits():
        row=[Counter() for _ in range(6)]
        for im in images:
            root_mask=(im&3)|((im>>2)&12)
            t=flag_type[im]
            if t!=255:
                assert root_mask==meta["root_types"][t] and meta["face_flag_masks"][t][flag_id[im]]==im
                row[t][flag_id[im]]+=8//meta["root_type_automorphisms"][t]
            row[5][vertex_flag[root_mask]]+=1
        assert sum(sum(c.values()) for c in row[:5])==48 and sum(row[5].values())==48
        rows.append((h,row))
    return rows
