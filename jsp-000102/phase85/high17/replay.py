from screen import *
from collections import defaultdict
def verify(t,mode=''):
    g=json.load(gzip.open(HERE/'geometry.json.gz'))
    if mode!='--prices-only':assert run17(t)==g
    W=g['words']
    assert len(W)==19684 and all(v==11 and len(w)==17 for v,w in W)
    if mode=='--geometry-only':return
    plans=json.load(gzip.open(HERE/'plans.json.gz'))
    assert len(W)==len(plans) and all(plans)
    work=defaultdict(list)
    for i,(c,e) in enumerate(plans):
        assert wedge.good(c,e)
        work[tuple(c)].append(i)
    build(t);nodes=0
    for cfg,ids in work.items():
        ans=runprice(t,[W[i]for i in ids],cfg)
        for i,r in zip(ids,ans,strict=True):
            assert wedge.good(cfg,r) and plans[i][1]==r
            nodes+=r[4]
        print(cfg,len(ids),flush=True)
    print('verified',len(W),'nodes',nodes)
if __name__=='__main__':
    if not __debug__ or sys.argv[1:] not in ([],['--prices-only'],['--geometry-only']):raise SystemExit(2)
    st=cpu(); wall=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp),sys.argv[-1]if len(sys.argv)>1 else '')
    print('CPU seconds',round(cpu()-st,3),'elapsed seconds',round(time.monotonic()-wall,3),
         'peak child KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
