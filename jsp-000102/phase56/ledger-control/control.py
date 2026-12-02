"""Produce and check a genuine square-free representative of remaining syndrome #353."""
import argparse
from collections import Counter
import gzip
from itertools import combinations
import json
from pathlib import Path
import random
from math import exp

HERE = Path(__file__).resolve().parent
STAGE = HERE.parent

def cube():
    edges = [(x, x | 1 << i) for x in range(256) for i in range(8) if not x >> i & 1]
    faces = []
    for i,j in combinations(range(8),2):
        for x in range(256):
            if x & ((1 << i) | (1 << j)): continue
            a,b = x | 1 << i, x | 1 << j
            c = a | b
            faces.append((x,i,j,((x,a),(x,b),(a,c),(b,c))))
    return edges,faces

def summary(g,faces,repair):
    assert len(g) == len(set(g))
    defects = [(x,i,j) for x,i,j,f in faces if sum(e in g for e in f)%2 == 0]
    hist = Counter(sum(e in g for e in f) for *_,f in faces)
    assert hist[4] == 0
    assert all(sum(e in (g ^ repair) for e in f)%2 for *_,f in faces)
    splits=[]
    for k in range(8):
        c=sum(k in (i,j) for x,i,j in defects)
        sides=[sum(k not in (i,j) and ((x >> k)&1)==b for x,i,j in defects) for b in (0,1)]
        splits.append([c,*sides])
    assert len(defects)==53 and min(r[0] for r in splits)==9 and any(r[0]==9 and sorted(r[1:])==[16,28] for r in splits)
    return {'edges':len(g),'histogram':[hist[i] for i in range(5)],'crossing_lower_upper_by_axis':splits,
            'support_codes':sorted(8*a+(a^b).bit_length()-1 for a,b in repair)}

def search(repair,faces,seed):
    rng=random.Random(20261203)
    star=[[tuple(sorted((x,x^1<<i))) for i in range(8)] for x in range(256)]
    start=seed^repair
    affected=[f for *_,f in faces if sum(e in start for e in f)%2==0]
    assert len(affected)==53
    by_vertex=[[] for _ in range(256)]
    for f in affected:
        for x in {v for e in f for v in e}:
            by_vertex[x].append(f)
    best=None
    for epoch in range(12):
        g=set(start)
        for step in range(6000):
            bad=[f for f in affected if all(e in g for e in f)] if step%7==0 else []
            if bad:
                x=rng.choice(rng.choice(rng.choice(bad)))
            else:x=rng.randrange(256)
            old=sum(all(e in g for e in f) for f in by_vertex[x])
            gain=8-2*sum(e in g for e in star[x])
            g.symmetric_difference_update(star[x])
            new=sum(all(e in g for e in f) for f in by_vertex[x])
            gain-=12*(new-old)
            temp=1.8*(1-step/6000)+0.17
            if gain<0 and rng.random()>=exp(gain/temp):
                g.symmetric_difference_update(star[x]);continue
            if (best is None or len(g)>len(best)) and not any(all(e in g for e in f) for f in affected):
                best=set(g)
    return best

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--search',action='store_true');a=ap.parse_args()
    codes=list(map(int,gzip.decompress((STAGE/'ledger/remaining.txt.gz').read_bytes()).splitlines()[353].split()))
    edges,faces=cube()
    repair={(e//8,(e//8)^(1<<(e%8))) for e in codes}
    out=HERE/'row353-control.edges'
    if a.search:
        seedfile=STAGE.parent.parent/'verification/q8_odd_square_682.json'
        witness={tuple(e) for e in json.loads(seedfile.read_bytes())['edges']}
        g=search(repair,faces,witness)
        if g is None: raise ValueError('no positive control')
        out.write_bytes(''.join(f'{u} {v}\n' for u,v in sorted(g)).encode())
    pairs=[tuple(map(int,l.split())) for l in out.read_bytes().splitlines()]
    assert len(pairs)==len(set(pairs)) and set(pairs)<=set(edges)
    g=set(pairs); result=summary(g,faces,repair)
    # Compare the actual graph to the literal Lean row masks.
    lean=HERE/'ControlData.lean'
    mask=sum(1<<(8*x+(x^y).bit_length()-1) for x,y in g)
    data=('import Physical\nnamespace Row353Control\ndef mask : Nat := '+str(mask)+
          '\nend Row353Control\n').encode()
    if a.search:
        lean.write_bytes(data)
        (HERE/'control.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    assert data==lean.read_bytes() and result==json.loads((HERE/'control.json').read_bytes())
    print(json.dumps(result))

if __name__=='__main__':main()
