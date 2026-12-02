"""Exact missing-heavy-position search with four monotone light coordinates."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from pathlib import Path
import argparse
import hashlib
import json
import time

HERE=Path(__file__).resolve().parent
def iso(d,k):
    return d*k-2*sum(x.bit_count() for x in range(k))

def run():
    start=time.process_time()
    ideals=[0,1]
    for dim in range(4):
        ideals=[a|(b<<(1<<dim)) for a in ideals for b in ideals if b&~a==0]
    assert len(ideals)==168
    normal=[[sum(1<<w for w in range(1<<d) if w>>i&1) for i in range(d)] for d in (4,7)]
    loc,axes=normal
    local={w:[(z,sum((z&q).bit_count()<<(8*i) for i,q in enumerate(loc))) for z in ideals if z.bit_count()==w] for w in range(17)}
    # Byte-separated marginal counters add without carries, since at most 40 vertices are chosen.
    wanted=sum(15<<(8*i) for i in range(4))
    allbits=(1<<128)-1
    faces=[((axes[i] if a else allbits^axes[i]) & (axes[j] if b else allbits^axes[j]),
            [k for k in range(7) if k not in (i,j)]) for i in range(7) for j in range(i)
           for a,b in product(range(2),repeat=2)]
    counts=Counter()
    witness=None
    masks_hash=hashlib.sha256()
    def half(positions,occ):
        table=defaultdict(list)
        for choices in product(*(local[occ[i]] for i in positions)):
            key=sum(p[1] for p in choices)
            word=sum(p[0]<<(16*i) for i,p in zip(positions,choices))
            table[key].append(word)
        return table
    for A,B,C in combinations_with_replacement((15,20),3):
        for z,a,b,c in product(range(17),repeat=4):
            d=A-z-a-b;e=B-z-a-c;f=C-z-b-c
            g=40-z-a-b-c-d-e-f
            occ=(g,f,e,c,d,b,a,z)
            if min(occ)<0 or max(occ)>16:continue
            if sum(iso(4,w) for w in occ)>40:continue
            # Fixing two of the three unrestricted coordinates leaves two downsets of Q4.
            # If both are nonempty, they meet at the zero coordinate and are linked.
            if any(sum(occ[i] for i in range(8) if i&pair==side)<5
                   for pair in (3,5,6) for side in range(8) if not side&~pair):continue
            counts['occupancies']+=1
            # Balance products of the numbers of ideals in the two tables.
            halves=[[],[]];cost=[1,1]
            for pos in sorted(range(8),key=lambda i:-len(local[occ[i]])):
                side=int(cost[1]<cost[0]);halves[side].append(pos);cost[side]*=len(local[occ[pos]])
            t1=half(halves[0],occ);t2=half(halves[1],occ)
            for k,ws in t1.items():
                if any((k>>(8*i))&255>15 for i in range(4)):continue
                for wa,wb in product(ws,t2.get(wanted-k,())):
                    w=wa|wb
                    counts['marginally_valid']+=1
                    caps=[]
                    for mask,js in faces:
                        v=w&mask;size=v.bit_count()
                        upper=112+4*size-sum((v&(v>>(1<<j))).bit_count() for j in js)
                        if upper<128:break
                        caps.append(upper)
                    else:
                        counts['all_84_at_least_128']+=1
                        if any(max(caps[i:i+4])<129 for i in range(0,84,4)):continue
                        counts['dense_corner_for_each_pair']+=1
                        masks_hash.update(w.to_bytes(16,'little'))
                        if witness is None:witness=hex(w)
    checked={'counts':dict(counts),'witness':witness,'ledger_sha256':masks_hash.hexdigest()}
    return checked,round(time.process_time()-start,4)

if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('--record',action='store_true')
    args=pa.parse_args();checked,cpu=run();p=HERE/'four.json'
    if args.record:p.write_text(json.dumps({'checked':checked,'cpu_seconds':cpu},indent=2)+'\n')
    else:assert checked==json.loads(p.read_text())['checked']
    print(checked,cpu)

