"""Portable verification of the labelled Q7/Q8 witnesses; Python standard library only."""
from pathlib import Path
from itertools import combinations
import hashlib
import json
import sys

HERE=Path(__file__).resolve().parent
def decode(s):
    w=bytes.fromhex(s)
    assert len(w)==128 and max(w)<128
    out=set()
    for x,v in enumerate(w):
        for d in range(7):
            y=x^(1<<d)
            assert (v>>d&1)==(w[y]>>d&1)
            if x<y and (v>>d&1):out.add((x,y))
    return out

def check(g,n):
    assert all(0<=a<b<1<<n and (a^b).bit_count()==1 for a,b in g)
    F=[0]*5
    for i,j in combinations(range(n),2):
        a,b=1<<i,1<<j
        for x in range(1<<n):
            if not(x&(a|b)):
                face=((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b))
                F[sum(e in g for e in face)]+=1
    assert sum(F)==n*(n-1)//2 * (1<<(n-2))
    return dict(count=len(g),direction=[sum(b-a==1<<d for a,b in g) for d in range(n)],squares=F)

def packing(g,n):
    even=[x for x in range(1<<n) if x.bit_count()%2==0]
    nb={x:[] for x in even}
    for x,y in sorted(g):
        if y in nb:x,y=y,x
        nb[x].append(y)
    mate={}
    def aug(x,seen):
        for y in nb[x]:
            if y in seen:continue
            seen.add(y)
            if y not in mate or aug(mate[y],seen):
                mate[y]=x
                return True
        return False
    for x in even:aug(x,set())
    stack=list(set(even)-set(mate.values()));L=set(stack);R=set()
    while stack:
        for y in nb[stack.pop()]:
            if y not in R:
                R.add(y);x=mate[y]
                if x not in L:L.add(x);stack.append(x)
    mask=L|{x for x in range(1<<n) if x.bit_count()%2 and x not in R}
    pairs={tuple(sorted((x,y))) for y,x in mate.items()}
    assert len({v for e in pairs for v in e})==2*len(pairs) and pairs<=g
    assert all(x not in mask or y not in mask for x,y in g) and len(mask)+len(pairs)==1<<n
    return mask,pairs

def compose(a,b,x):
    return a|{(l+128,r+128) for l,r in b}|{(v,v+128) for v in x}
def fill(common,initial):
    s=set(initial)
    while len(s)<85:
        x=min(set(range(128))-s,key=lambda x:(sum(tuple(sorted((x,y))) in common for y in s),x))
        s.add(x)
    return s

def main():
    rec=json.loads((HERE/"search.json").read_bytes())["checked"]
    report={}
    for key,c in sorted(rec["best"].items()):
        a,b=map(decode,[c["left"],c["right"]]);sa,sb=check(a,7),check(b,7)
        assert sa["squares"][4]==sb["squares"][4]==0 and len(a)+len(b)==598
        assert sorted(x+y for x,y in zip(sa["direction"],sb["direction"]))==[85]*6+[88]
        spots,pairs=packing(a&b,7)
        assert len(pairs)==c["matching"]
        legal=compose(a,b,spots);forced=compose(a,b,fill(a&b,spots))
        sl,sf=check(legal,8),check(forced,8)
        assert sl["squares"][-1]==0 and len(legal)==598+128-len(pairs)
        assert len(forced)==683 and sorted(sf["direction"])==[85]*7+[88]
        report[key]=dict(shores=[sa,sb],matching=sorted(map(list,pairs)),legal=sl,A=sf)
        if key in {"0-1","0-2"}:
            for suffix,edges in [("clean",legal),("A",forced)]:
                path=HERE/f"pair-{key}-{suffix}.edges"
                raw="".join(f"{l} {r}\n" for l,r in sorted(edges)).encode()
                if "--record" in sys.argv:path.write_bytes(raw)
                assert raw==path.read_bytes()
                lines=[tuple(map(int,z.split())) for z in path.read_bytes().splitlines()]
                assert len(lines)==len(set(lines)) and check(set(lines),8)==(sl if suffix=="clean" else sf)
                report[key][suffix+"_sha256"]=hashlib.sha256(raw).hexdigest()
    f=HERE/"physical.json"
    if "--record" in sys.argv:f.write_text(json.dumps(report,indent=1)+"\n")
    else:assert report==json.loads(f.read_bytes())
    print({k:(r["legal"]["count"],r["A"]["squares"][-1]) for k,r in report.items()})

if __name__=="__main__":main()
