"""Enumerate the whole independent three-vertex-shore case on the two labelled Q7 facets."""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import gzip
import json
import hashlib
import runpy
import time

HERE=Path(__file__).resolve().parent
key=runpy.run_path(str(HERE.parents[1]/"phase57/canonical_key.py"))["key"]
def edges_at(x):
    return tuple(8*(x&~(1<<i))+i for i in range(7))
def squares(e):
    x,i=divmod(e,8)
    return tuple((x & ~((1<<i)|(1<<j)),(1<<i)|(1<<j)) for j in range(7) if i!=j)
def distances(t):
    return tuple(sorted((x^y).bit_count() for x,y in combinations(t,2)))
def main(record):
    start=time.process_time()
    representatives={}
    for x,y in combinations(range(1,128),2):
        d=distances([0,x,y])
        if d[0]>1:
            representatives.setdefault(d,(0,x,y))
    all_classes={}
    tally={}
    for d,shore in sorted(representatives.items()):
        stars=list(map(edges_at,shore))
        incident=set().union(*stars)
        assert len(incident)==21
        face_number={f:i for i,f in enumerate(sorted({f for e in incident for f in squares(e)}))}
        masks={e:sum(1<<face_number[f] for f in squares(e)) for e in incident}
        def choices(star,k):
            group=[]
            for es in combinations(star,k):
                syndrome=0
                for e in es: syndrome ^= masks[e]
                group.append((es,syndrome))
            return group
        combs=[{k:choices(star,k) for k in (2,3)} for star in stars]
        cnt=Counter()
        for short in range(3):
            for a,b,c in product(*(combs[i][2 if short==i else 3] for i in range(3))):
                cnt["tested_upper"]+=1
                if (a[1]^b[1]^c[1]).bit_count()!=28:
                    continue
                cnt["upper_28"]+=1
                upper=tuple(sorted(a[0]+b[0]+c[0]))
                available=tuple(sorted(incident.difference(upper)))
                assert len(available)==13
                for lower in combinations(available,4):
                    if (masks[lower[0]]^masks[lower[1]]^masks[lower[2]]^masks[lower[3]]).bit_count()!=16:
                        continue
                    cnt["lower_16"]+=1
                    # Keep every labelled placement; even non-minimal A is safe overcoverage.
                    w=tuple(sorted((*lower,*(e+1024 for e in upper),*(8*v+7 for v in shore))))
                    parity=0
                    for e in w: parity^=1<<(e%8)
                    if parity.bit_count() not in (1,7):
                        continue
                    cnt["A_parity_placements"]+=1
                    sig,_=key([(e//8,e//8^(1<<(e%8))) for e in w])
                    if sig not in all_classes or w<all_classes[sig]:
                        all_classes[sig]=w
        tally[str(d)]=dict(cnt)
    words=sorted(all_classes.values())
    raw=b"".join((" ".join(map(str,w))+"\n").encode() for w in words)
    result=dict(representatives={str(k):v for k,v in sorted(representatives.items())},
                census=tally,possible_A_signatures=len(words),sha256=hashlib.sha256(raw).hexdigest())
    dest=HERE/"independent-shore.json"; data=HERE/"independent-words.txt.gz"
    if record:
        dest.write_text(json.dumps(result,indent=2)+"\n")
        data.write_bytes(gzip.compress(raw,mtime=0))
    else:
        assert json.loads(dest.read_bytes())==json.loads(json.dumps(result))
        assert gzip.decompress(data.read_bytes())==raw
    print("orbits",len(tally),"nonempty",[(k,v) for k,v in tally.items() if v.get("upper_28")],
          "A classes",len(words),"CPU seconds",round(time.process_time()-start,3))

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--record",action="store_true")
    main(ap.parse_args().record)

