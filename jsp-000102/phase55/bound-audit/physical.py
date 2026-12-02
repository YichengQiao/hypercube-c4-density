"""Direct Q4 restriction and incidence counts inside each seven-cube."""
import json,sys
from pathlib import Path
from itertools import combinations
H=Path(__file__).resolve().parent
J=H.parents[1]
def read(name):return json.loads((J/name).read_bytes())
def checked(name):return read(name)['checked']
def edges(n):
    return [(v,v|1<<i) for i in range(n) for v in range(1<<n) if not v>>i&1]
def faces(n,k):
    ix={e:t for t,e in enumerate(edges(n))}
    for chosen in combinations(range(n),k):
        free=tuple(reversed(chosen)); axes=set(chosen); f=sum(1<<j for j in axes)
        for origin in range(1<<n):
            if origin&f:continue
            vs=[origin|sum((1<<j) for i,j in enumerate(free) if not x>>i&1) for x in range(1<<k)]
            index=[ix[tuple(sorted((vs[a],vs[b])))] for a,b in edges(k)]
            sides=[2*j+((origin>>j)&1) for j in range(n) if j not in axes]
            yield sides,index
def cut(w,indices):return sum((w>>t&1)<<j for j,t in enumerate(indices))

def physical():
    sys.path.insert(0,str(J/'phase16/lift_audit'))
    from corners import four_scores
    fees=four_scores(); cap=80000000000000
    regs=list(faces(7,4)); assert len(regs)==280
    catalog=checked('phase55/window/catalogue.json'); assert len(catalog['classes'])==11
    five=list(faces(6,5)); direct6=list(faces(6,4)); spans=[]
    for cost,word,mult,ec,_ in catalog['classes']:
        assert ec==word.bit_count() and 2*sum(fees.get(cut(word,idx),cap) for _,idx in direct6)==cost
        spans.append(sorted({cut(word,idx).bit_count() for _,idx in five}))
    assert spans[-1]==[40] and all(40 not in a for a in spans[:6])
    gap=checked('phase55/flat/gap.json')['classes']
    high={r['word'] for r in read('phase53/price/joint.json')}
    assert {r['word'] for r in gap['0']}==high and '1' not in gap
    oracle=checked('phase55/bound/reprice.json'); prices={}
    for d in (2,3,4,5):
        rows={}
        for rec in gap[str(d)]:
            h=rec['word'];word=int(h,16); p=[0]*14
            for sides,idx in regs:
                v=2*fees.get(cut(word,idx),cap)
                for side in sides:p[side]+=v
            rows[h]=sum(sorted(p)[:d])
        assert rows==dict(oracle[str(d)])
        prices[d]=min(rows.values())
    return {'counts':{k:len(v) for k,v in gap.items()},'Q5_edge_spectra':spans,'prices':prices}

