"""Place the upper repair against every shore of distances (1,d,d+1), d>=2."""
import argparse
from collections import Counter
from functools import cache
import gzip
import hashlib
from itertools import combinations,permutations
import json
from pathlib import Path
import runpy
import time

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
key=runpy.run_path(str(J/"phase57/canonical_key.py"))["key"]

def ep(e):
    x,i=divmod(e,8)
    return x,x^(1<<i)
def edge(x,i):
    return 8*(x&~(1<<i))+i
def star(x):
    return {edge(x,i) for i in range(7)}
EDGES=sorted({e for x in range(128) for e in star(x)})
FACES={}
ADJ={}
MASK={}
for e in EDGES:
    x,i=divmod(e,8)
    fs=[]
    near=set()
    for j in range(7):
        if i==j:continue
        axes=(1<<i)|(1<<j);base=x&~axes
        ids=(base,axes)
        fs.append(FACES.setdefault(ids,len(FACES)))
        near.update([edge(base,i),edge(base,j),edge(base^(1<<i),j),edge(base^(1<<j),i)])
    ADJ[e]=near-{e}
    MASK[e]=sum(1<<f for f in fs)
assert len(FACES)==672 and len(EDGES)==448
@cache
def maps(ab,az,target):
    ai=ab.bit_length()-1
    assert ab.bit_count()==1 and az&ab==0
    src=[i for i in range(7) if (az>>i)&1]
    dst=[i for i in range(7) if (target>>i)&1]
    other=set(range(7))-set(src)-{ai}
    rest=set(range(7))-set(dst)-{0}
    result=[]
    for first in permutations(dst):
        for second in permutations(sorted(rest)):
            p=dict(zip([ai,*src,*sorted(other)],[0,*first,*second]))
            v=bytes(sum(((x>>i)&1)<<p[i] for i in range(7)) for x in range(128))
            result.append((v,tuple(p[i] for i in range(7))))
    return result
def upper_representatives(d):
    census=json.loads((J/"phase59/triads/census.json").read_bytes())
    target=(1<<(d+1))-2
    uppers=set();qualifying=0
    for word in census["seeds"]:
        deg=Counter(v for e in word for v in ep(e))
        assert max(deg.values())<=3 and len(set(word))==8
        for u,v in combinations(deg,2):
            ab=u^v
            if ab.bit_count()!=1:continue
            pairhit=deg[u]+deg[v]-2*(edge(u,ab.bit_length()-1) in word)
            if pairhit+3<7:continue
            for z in deg:
                i,j=(u^z).bit_count(),(v^z).bit_count()
                if sorted((i,j))!=[d,d+1] or pairhit+deg[z] not in (7,8):continue
                origin=u if i==d else v
                az=origin^z
                qualifying+=1
                shifted=[(x^origin,y^origin,e%8) for e in word for x,y in [ep(e)]]
                uppers.add(min(tuple(sorted(8*min(vm[x],vm[y])+p[a] for x,y,a in shifted))
                               for vm,p in maps(ab,az,target)))
    expected=next(r["qualifying"] for r in census["rows"] if r["distances"]==[1,d,d+1])
    assert qualifying==expected
    return target,sorted(uppers),qualifying
def delta(es):
    out=0
    for e in es:out^=MASK[e]
    return out
def column(es):
    v=0
    for e in es:v^=1<<(e%8)
    return v
def lowers(h):
    if len(h)==13:
        for w in combinations(sorted(h),4):
            if delta(w).bit_count()==16:yield w
    else:
        assert len(h)==11
        for p in combinations(sorted(h),3):
            prefix=delta(p)
            assert prefix.bit_count()>10
            for e in (ADJ[p[0]]|ADJ[p[1]]|ADJ[p[2]])-h:
                if (prefix^MASK[e]).bit_count()==16:yield tuple(sorted((*p,e)))
def main(d,record):
    start=time.process_time()
    t,uppers,qualifying=upper_representatives(d)
    shore=(0,1,t)
    cut=star(0)^star(1)^star(t)
    assert len(cut)==19
    classes={};counts=Counter();hcounts=Counter()
    for b in uppers:
        h=cut^set(b)
        assert len(h) in (11,13) and delta(b).bit_count()==28
        hcounts[len(h)]+=1
        for a in lowers(h):
            assert len(set(a)^h)==9
            counts["labelled_lower"]+=1
            if (column(a)^column(b)).bit_count() not in (0,6):continue
            counts["A_parity"]+=1
            w=tuple(sorted((*a,*(1024+e for e in b),*(8*x+7 for x in shore))))
            sig,_=key([ep(e) for e in w])
            if min(sum(bool(k&(1<<i)) for k in sig) for i in range(8))<9:continue
            counts["min9"]+=1
            if sig not in classes or w<classes[sig]:classes[sig]=w
    raw=b"".join((" ".join(map(str,w))+"\n").encode() for w in sorted(classes.values()))
    result=dict(distance=d,upper_shores=qualifying,upper_representatives=len(uppers),H=dict(hcounts),
                counts=dict(counts),classes=len(classes),sha256=hashlib.sha256(raw).hexdigest())
    words=HERE/f"d{d}.txt.gz";dest=HERE/f"d{d}.json"
    if record:
        words.write_bytes(gzip.compress(raw,mtime=0))
        dest.write_text(json.dumps(result,indent=2)+"\n")
    else:
        assert json.loads(dest.read_bytes())==json.loads(json.dumps(result))
        assert gzip.decompress(words.read_bytes())==raw
    print(result,"CPU",round(time.process_time()-start,3),flush=True)
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("d",type=int,choices=range(2,7));ap.add_argument("--record",action="store_true");a=ap.parse_args();main(a.d,a.record)

