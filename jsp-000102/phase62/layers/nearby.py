"""Exact same-axis exchanges with complete five-, six-, and seven-face size checks."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import json,time,sys
P=Path(__file__).resolve().parent
E=[(x,y) for x in range(256) for y in range(x+1,256) if (x^y).bit_count()==1]
D=[(x^y).bit_length()-1 for x,y in E]
def prepare(G):
    inc=[0]*1024;occ=[0]*5;face=0;ids={e:k for k,e in enumerate(E)}
    for i,j in combinations(range(8),2):
        a,b=1<<i,1<<j
        for x in range(256):
            if x&(a|b):continue
            q=[ids[e] for e in ((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b))]
            for e in q:inc[e]|=1<<face
            occ[sum(e in G for e in q)]|=1<<face;face+=1
    fc=[0]*1024;eq=over=idx=0
    for n,limit in ((5,56),(6,132),(7,304)):
        for T in combinations(range(8),8-n):
            m=sum(1<<j for j in T);bins={}
            for e,(x,y) in enumerate(E):
                if not (x^y)&m:bins.setdefault(x&m,[]).append(e)
            for _,ee in sorted(bins.items()):
                size=sum(k in G for k in ee)
                if size>limit+1:return inc,occ,None,None,None
                if size>=limit:
                    if size==limit:eq|=1<<idx
                    else:over|=1<<idx
                    for e in ee:fc[e]|=1<<idx
                    idx+=1
    return inc,occ,fc,eq,over
def scan(G):
    inc,occ,fc,eq,over=prepare(G)
    assert fc is not None
    base=[v.bit_count() for v in occ];z0=base[0];f0=base[4];d0=sum(base[::2])
    best=None;hist=Counter();count=0
    for i in range(8):
        rm=[k for k in G if D[k]==i];add=[k for k in range(1024) if k not in G and D[k]==i]
        for e in sorted(rm):
            for b in add:
                count+=1
                if over & ~(fc[e]&~fc[b]) or eq & fc[b] & ~fc[e]:continue
                rmq=inc[e]&~inc[b];aq=inc[b]&~inc[e];diff=rmq|aq
                z=z0+(rmq&occ[1]).bit_count()-(aq&occ[0]).bit_count()
                if z<9:continue
                d=d0+2*(diff&(occ[1]|occ[3])).bit_count()-diff.bit_count()
                if d<53:continue
                f=f0-(rmq&occ[4]).bit_count()+(aq&occ[3]).bit_count()
                hist[f]+=1
                if best is None or (f,e,b)<best:best=(f,e,b)
    return count,sorted(hist.items()),best
def main(record):
    t=time.process_time();f=P/'best-z9.edges';G={E.index(tuple(map(int,l.split()))) for l in f.read_bytes().splitlines()}
    nr,hist,b=scan(G);assert b
    _,rm,add=b;H=(G-{rm})|{add}
    passes=[nr,hist,b];path=P/'capped-A.edges'
    f=path
    if record:path.write_text(''.join(f'{E[e][0]} {E[e][1]}\n' for e in sorted(H)))
    else:assert {E.index(tuple(map(int,l.split()))) for l in path.read_bytes().splitlines()}==H
    # Audit the entire single-pair neighborhood of the resulting physical control.
    other=scan(H);out=json.loads(json.dumps([passes,other]))
    cost=round(time.process_time()-t,3);r=P/'nearby.json'
    if record:r.write_text(json.dumps(dict(checked=out,cpu=cost),indent=1)+'\n')
    else:assert json.loads(r.read_bytes())['checked']==out
    print(out,cost)
if __name__=='__main__':main('--record' in sys.argv)
