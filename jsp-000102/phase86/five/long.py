"""Reprice the nineteen-edit words using their phase-85 plans."""
from pilot import *
import collections,tempfile
def verify(root,t):
    src=gzip.decompress((root/'5.gz').read_bytes())
    assert hashlib.sha256(src).hexdigest()==json.loads((J/'phase85/open17/5.json').read_bytes())['checked']['sha']
    W=json.loads(src)['words'];del src
    radius=J/'phase85/radius'
    ws=json.load(gzip.open(radius/'geometry.json.gz'))['words']
    plans=json.load(gzip.open(radius/'plans.json.gz'))
    q=next(z for z in json.load(gzip.open(J/'phase85/open17/identified.gz'))['checked']if z['v']==5)
    assert q['short']==246924
    pairs=q['pairs']
    assert [i for i,j in pairs]==list(range(246924,len(W)))
    assert sorted(j for i,j in pairs)==[j for j,(v,w) in enumerate(ws) if v==5]
    print('literal',sum(W[i]==ws[j] for i,j in pairs),'of',len(pairs),flush=True)
    assert len(pairs)==572 and all(W[i]==ws[j] for i,j in pairs)
    sys.path.insert(0,str(radius))
    import wedge
    wedge.build(t)
    batches=collections.defaultdict(list)
    for i,j in pairs:
        c,r=plans[j]
        assert wedge.good(c,r)
        batches[tuple(c)].append((W[i],r))
    for c,items in batches.items():
        rows,rs=zip(*items)
        got=wedge.runprice(t,rows,c)
        assert list(rs)==got
    print('verified',len(pairs),'radius prices')
if __name__=='__main__':
    if not __debug__:raise ValueError()
    s=cpu()
    with tempfile.TemporaryDirectory() as t:verify(Path(sys.argv[1]),Path(t))
    print('CPU seconds',round(cpu()-s,3))
