from price import *
import generate as geo
from discover import store
import hashlib,tempfile
P=D/'plans.gz';G=D/'geometry.gz'
def sha(f):return hashlib.sha256(gzip.decompress(f.read_bytes())).hexdigest()
def seal(t):
    p=[];ids=list(range(41791));c=[]
    for k in range(16):
        f=json.load(gzip.open(t/f'p{k}.gz'));cfg,rr,rest=f['checked']
        assert [i for i,u in rr]==ids
        assert rest==[i for i,u in rr if not fuse.good(cfg,u)]
        c.append([cfg,len(ids),len(rest),f['cpu']])
        if len(ids)!=len(rest):p.append([cfg,[[i,u]for i,u in rr if fuse.good(cfg,u)]])
        ids=rest
    assert ids==[361,362]
    store(P,p)
    (D/'cost.json').write_text(json.dumps(dict(geometry_sha=sha(G),plans_sha=sha(P),rounds=c),indent=2)+'\n')
def read():
    c=json.loads((D/'cost.json').read_text())
    assert (c['geometry_sha'],c['plans_sha'])==(sha(G),sha(P))
    g=json.load(gzip.open(G));p=json.load(gzip.open(P));W=[w for _,w in g['words']]
    assert g['rows']==geo.rows()and max(map(len,W))==21
    assert len(W)==41791 and sorted([i for cfg,r in p for i,u in r]+[361,362])==list(range(len(W)))
    assert all(fuse.good(cfg,u)for cfg,r in p for i,u in r)
    assert W[361]==list(range(5,150,8)) and W[362]==list(range(5,126,8))+[364,372,380]
    return g,p,W
def replay(t,scope):
    g,p,W=read();costs={}
    st=cpu()
    if scope=='full':
        geo.compile(t);geo.seeds(t,True);geo.geometry(t,range(1,14,2),1e9)
        assert geo.pack(t,geo.rows())==g
        costs['geometry']=cpu()-st;st=cpu()
    if scope in ('prices','full'):
        prep(t);n=0
        for cfg,rr in p:
            assert run(t,W,[i for i,u in rr],cfg)==[cfg,rr,[]]
            n+=len(rr);print('priced',n,flush=True)
        costs['prices']=cpu()-st;st=cpu()
    if scope in ('scalar','full'):
        prep(t,True);n=0
        for cfg,rr in p:
            idx=[i for i,u in rr[::max(1,len(rr)//24)]]
            assert not run(t,W,idx,cfg,True)[-1]
            n+=len(idx)
        print('scalar samples',n,flush=True)
        costs['scalar']=cpu()-st;costs['scalar_rows']=n
    print(costs,flush=True)
    if '--record'in sys.argv:
        assert scope=='full'
        (D/'cold.json').write_text(json.dumps(dict(cpu=costs,geometry_sha=sha(G),plans_sha=sha(P)),indent=2)+'\n')
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    mode=sys.argv[1] if len(sys.argv)>1 else 'full'
    if mode=='seal':seal(Path(sys.argv[2]))
    else:
        assert mode in ('check','full','prices','scalar')
        with tempfile.TemporaryDirectory() as tmp:replay(Path(tmp),mode)
