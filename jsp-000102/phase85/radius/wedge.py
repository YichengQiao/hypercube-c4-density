from generate import *
sys.path.insert(0,str(M))
import price,os
def build(t):
    code=inspect.getsource(price.build)
    code=code.replace('assert(n==17)','assert(n==19||n==21)').replace('?-56:','?-58:')
    code=code.replace('width<=24")','width<=24").replace("pool.size()==55","pool.size()==57")')
    env=dict(vars(price));exec(code,env)
    env['build'](t)
def runprice(t,rows,cfg):
    cap,width,style,mode=cfg[:4]
    if len(cfg)>4:
        s=cfg[4]
        def turn(e):
            x=e//8
            return 8*(((x<<s)|(x>>(8-s)))&255)+(e%8+s)%8
        rows=[(v,[turn(e)for e in w]) for v,w in rows]
    src=''.join(str(len(w))+' '+' '.join(map(str,w))+' 0\n' for _,w in rows)
    assert all(len(w) in (19,21) for _,w in rows)
    assert not os.environ.get('CUBE48_EMIT_PLAN')
    out=sp.check_output([t/'price',str(cap),str(width),str(style)],env={**os.environ,'TWEAK':str(mode)},input=src.encode())
    rs=[list(map(int,s.split())) if s!=b'x' else [0] for s in out.splitlines()]
    assert len(rs)==len(rows)
    return rs
def good(cfg,r):return len(r)==8 and r[-2:]==[0,1] and 0<=r[-4]<cfg[0]
def discover(t,W,cfg):
    f=t/'decisions.json.gz'
    plans=json.load(gzip.open(f))if f.exists() else [None]*len(W)
    candidates=[i for i,x in enumerate(plans) if x is None]
    for k in range(0,len(candidates),64):
        ids=candidates[k:k+64]
        rs=runprice(t,[W[i]for i in ids],cfg)
        for i,r in zip(ids,rs,strict=True):
            if good(cfg,r):plans[i]=[cfg,r]
        f.write_bytes(gzip.compress(json.dumps(plans).encode(),mtime=0))
        print(k,Counter(('x' if len(r)==1 else r[-1])for r in rs),flush=True)
    print('remaining',plans.count(None))
if __name__=='__main__':
    t=Path('/tmp/r85')
    W=json.load(gzip.open(D/'geometry.json.gz'))['words']
    if not (t/'price').exists():build(t)
    discover(t,W,list(map(int,sys.argv[1:])))
