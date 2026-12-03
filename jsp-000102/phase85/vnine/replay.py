from speed import *
import hashlib
def geometry(t):
    rows=[r for r in groups(17)if r[0]==9]
    catalogues(t,rows)
    mid.groups=lambda _:rows
    mid.trial(t,[9])
    return pack(t,rows)
def read():
    G=json.load(gzip.open(HERE85/'geometry.json.gz'))
    W=G['words']
    assert len(G['rows'])==76 and len(W)==75973 and all(v==9 for v,w in W)
    assert all(len(w)==17 for v,w in W[:-1]) and len(W[-1][1])==19
    assert W[-1] in json.load(gzip.open(D/'geometry.json.gz'))['words']
    F=json.load(gzip.open(HERE85/'decisions.json.gz'))
    cfg,rs=F['cfg'],F['rows']
    assert cfg==[1,20,0,0] and len(rs)==len(W)
    assert all(i==k for k,(i,r) in enumerate(rs))
    closed={i for i,r in rs if wedge.good(cfg,r) and r[0]<=0}
    tail=sorted(set(range(len(W)-1))-closed)
    print(len(rs),'assessed',len(closed),'closed by direct price,',len(tail),'length-17 rows remaining')
    return G,cfg,rs,tail
def verify(t,mode):
    G,cfg,rs,tail=read()
    assert tail==json.load(gzip.open(HERE85/'tail.json.gz'))
    W=G['words']
    if mode=='--ledger':return
    if mode in ('','--geometry-only'):assert geometry(t)==G
    if mode=='--geometry-only':return
    build(t)
    k=json.load(gzip.open(D/'geometry.json.gz'))['words'].index(W[-1])
    plan,proof=json.load(gzip.open(D/'plans.json.gz'))[k]
    assert wedge.good(plan,proof) and runprice(t,W[-1:],plan)==[proof]
    print('verified radius row',k)
    standard=mode in ('--check','--check-sample')
    if not standard:fast(t);direct(t)
    if mode=='--check-sample':rs=rs[::401]
    for start in range(0,len(rs),512):
        items=rs[start:start+512]
        ans=runprice(t if standard else t/'direct',[W[i]for i,r in items],cfg)
        for (i,r),u in zip(items,ans,strict=True):
            if standard:
                assert u[:2]==r[:2]
                if wedge.good(cfg,r): assert wedge.good(cfg,u)
            else: assert u==r
    print('verified',len(rs),'with','standard' if standard else 'fast','worker')
if __name__=='__main__':
    if not __debug__ or sys.argv[1:] not in ([],['--ledger'],['--geometry-only'],['--prices-only'],['--check'],['--check-sample']):raise SystemExit(2)
    st=cpu();wall=time.monotonic()
    with tempfile.TemporaryDirectory()as tmp:verify(Path(tmp),sys.argv[1]if len(sys.argv)>1 else '')
    print('CPU seconds',round(cpu()-st,3),'elapsed seconds',round(time.monotonic()-wall,3),
          'peak child KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
