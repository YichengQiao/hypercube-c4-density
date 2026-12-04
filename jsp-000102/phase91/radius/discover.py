"""Regenerate successful plans or test each open chart by bounded rounds."""
from price import *
def store(f,obj):
    f.write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),mtime=0))
def discover(t,k,cfg,limit=None):
    st=cpu()
    W=[w for v,w in json.load(gzip.open(D/'geometry.gz'))['words']]
    ids=list(range(len(W)))if k==0 else json.load(gzip.open(t/f'p{k-1}.gz'))['checked'][-1]
    if limit:ids=ids[:limit]
    items=run(t,W,ids,cfg)
    print(len(ids),len(items[-1]),cfg,cpu()-st,flush=True)
    store(t/f'p{k}.gz',dict(cpu=cpu()-st,checked=items))
def pilot(t):
    st=cpu();W=[]
    for pat in ['9_*.gz','7_*.gz','1_*.gz','5_*.gz','3_*.gz']:
        rows=[r[1:]for f in sorted(t.glob(pat))for r in json.load(gzip.open(f))if r[0]=='word']
        W.extend(rows[::max(1,len(rows)//300)])
    for cfg in [[16000,18,1,4],[40000,19,1,4]]:
        t0=cpu();items=run(t,W,list(range(len(W))),cfg)
        print(cfg,len(W),len(items[-1]),cpu()-t0,flush=True)
    print('cpu',cpu()-st,flush=True)
if __name__=='__main__':
    t=Path(sys.argv[1])
    if sys.argv[2]=='pilot':pilot(t)
    else:discover(t,int(sys.argv[2]),list(map(int,sys.argv[3:7])))
