"""An actual square-free member of adjacent row zero and a one-unit target threshold control."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import argparse,json,time
from encoder import HERE,ALL,physical

def run():
    t0=time.process_time()
    T=set(ALL[0]);E=physical.edges
    def ep(e):return e//8,(e//8)^(1<<(e%8))
    F=[frozenset(f) for f in physical.faces]
    D=[f for f in F if len(f&T)%2]
    assert len(D)==53
    bits={e:((e//8 & ((1<<(e%8))-1)).bit_count() ^ (e in T))&1 for e in E}
    rng=Random(59)
    for trial in range(100000):
        spin=rng.getrandbits(256)
        def inside(e):
            x,y=ep(e);return (bits[e]^(spin>>x)^(spin>>y))&1
        if all(not all(map(inside,f)) for f in D):break
    else:raise ValueError('control search exhausted')
    g={e for e in E if inside(e)};u=g|T
    # Independent face enumeration starts from pairs of opposite vertices.
    diagonals=set()
    for x,y in combinations(range(256),2):
        d=x^y
        if d.bit_count()!=2:continue
        a=d&-d;b=a^d
        diagonals.add(frozenset(8*min(z,z^k)+k.bit_length()-1 for z,k in ((x,a),(x,b),(y,a),(y,b))))
    even=[f for f in diagonals if not len(f&g)%2];assert set(even)==set(D)
    hist=[sum(len(f&g)==j for f in diagonals) for j in range(5)]
    assert len(diagonals)==1792 and hist[4]==0
    roots={x for e in T for x in ep(e)}|{x for f in even for e in f for x in ep(e)}
    def q(g):
        ds=[sum(8*(x&~(1<<i))+i in g for i in range(8)) for x in roots]
        return sum((d-5)*(d-6)//2 for d in ds)
    def opposite(f,g):return len(f&g)==2 and len({e%8 for e in f&g})==1
    q1=sum(f<=u for f in diagonals)-sum(opposite(f,u) for f in diagonals)-q(u)-3*len(T-g)
    q2=hist[0]-sum(opposite(f,g) for f in diagonals)-q(g)
    cutoff=(2048+min(q1,q2))//3
    assert len(g)<=cutoff<683
    valid=[]
    for target in (cutoff,cutoff+1):
        c,geom=physical.make(0,None,spins=False,roots_mode='empties',target=target)
        m=c.extend_raw(g)
        ok=all(any(m[abs(l)]==(l>0) for l in cl) for cl in c.cl)
        # Because every disjoint face in this actual graph is odd, every parity extension passes.
        assert all(len(f&g)%2 for f in diagonals if not f&T)
        valid.append(ok)
    assert valid==[True,False]
    return dict(row=0,trial=trial,spin_hex=hex(spin),physical_edges=sorted(g),edge_count=len(g),
        even_squares=53,square_histogram=hist,threshold=cutoff,accepts_fixed_assignment=valid,
        cpu_seconds=round(time.process_time()-t0,4))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');a=p.parse_args()
    result=run();dest=HERE/'control.json'
    if a.record:dest.write_text(json.dumps(result,separators=(',',':'))+'\n')
    expected=json.loads(dest.read_bytes());assert all(expected[k]==v for k,v in result.items() if k!='cpu_seconds')
    print(result['edge_count'],result['square_histogram'],result['threshold'],result['cpu_seconds'])
