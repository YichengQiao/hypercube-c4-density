"""Check the sharpness example directly from hex and four repair/packing pairs."""
from pathlib import Path
from itertools import combinations
import json,time,hashlib
if not __debug__:raise RuntimeError("Do not disable assertions")
start=time.process_time()
D=Path(__file__).resolve().parent
e={(u,v) for u in range(256)for v in range(u+1,256)if (u^v).bit_count()==1}
def slot(xy):
    x,y=sorted(xy)
    return 8*x+(x^y).bit_length()-1
edges=set(map(slot,e))
F=set()
for x in range(256):
    for y,z in combinations((x^(1<<i)for i in range(8)),2):
        w=x^y^z
        F.add(frozenset(map(slot,[(x,y),(x,z),(w,y),(w,z)])))
assert len(F)==1792 and len(edges)==1024
buf=(D/'witness.json').read_bytes()
d=json.loads(buf)
z=int(d['graph'],16)
G={i for i in edges if z>>i&1}
assert sum(1<<i for i in G)==z and len(G)==d['size']==665
assert not any(f<=G for f in F)
assert d['cuts']==[5,6,7] and len(d['packs'])==len(d['horizontal'])==3
def check(c,Q,P,n):
    fs={s for s in F if all(i%8!=c for i in s)}
    assert set(Q)<=edges and len(set(Q))==len(Q)==len(P)==n
    assert all(i%8!=c for i in Q)
    assert all(len((G^set(Q))&f)%2==1 for f in fs)
    covered=set()
    for a in P:
        a=frozenset(a)
        assert a in fs and not covered&a and len(G&a)%2==0
        covered.update(a)
    return dict(cut=c,required_squares=len(fs),distance=n)
rows=[check(-1,d['to_full'],d['disjoint'],17)]
rows += [check(c,q,p,11)for c,q,p in zip(d['cuts'],d['horizontal'],d['packs'])]
assert len(G^set(d["to_full"]))==682
print(json.dumps(dict(input_sha256=hashlib.sha256(buf).hexdigest(),rows=rows,
                      cpu_seconds=time.process_time()-start),indent=2))
