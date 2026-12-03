"""Q8 diagonal check, separate from the factor-table and Lean calculations."""
import gzip,itertools,hashlib,json,sys
from pathlib import Path
P=Path(__file__).resolve().parent
def addr(v,w):
    d=v^w
    assert d.bit_count()==1 and 0<=v<256 and 0<=w<256
    return 8*min(v,w)+d.bit_length()-1
def run():
    if not __debug__:raise RuntimeError('no -O')
    raw=gzip.decompress((P.parents[1]/'phase56/ledger/remaining.txt.gz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()=='64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea'
    T=set(map(int,raw.splitlines()[491].split()))
    assert len(T)==15
    F=set()
    for v,w in itertools.combinations(range(256),2):
        if (v^w).bit_count()!=2:continue
        bits=[1<<i for i in range(8) if (v^w)>>i&1]
        F.add(frozenset(addr(t,v^b)for b in bits for t in [v,w]))
    assert len(F)==1792
    seed=json.loads((P.parents[2]/'verification/q8_odd_square_682.json').read_bytes())['edges']
    H={addr(*e)for e in seed}
    assert len(H)==len(seed)==682 and all(len(f&H)%2 for f in F)
    D={f for f in F if len(f&T)%2}
    assert len(D)==53
    def hist(G):
        assert {f for f in F if not len(f&G)%2}==D
        return [sum(len(f&G)==i for f in F)for i in range(5)]
    g=H^T
    before=hist(g)
    assert len(g)==679 and before[4]==11
    stars=[40,160,232,49]
    for v in stars:g^={addr(v,v^(1<<i))for i in range(8)}
    after=hist(g)
    assert len(g)==665 and after[4]==0
    report=dict(switches=sorted(T),stars=stars,before679=before,after665=after)
    q=P/'control.json'
    if '--record' in sys.argv:q.write_bytes((json.dumps(report,indent=2)+'\n').encode())
    assert json.loads(q.read_bytes())==report
    print(report)
if __name__=='__main__':run()
