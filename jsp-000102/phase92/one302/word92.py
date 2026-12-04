"""Test common words that miss at most one required crossing site."""
from clusters import *
import inspect,try2,wide
from try2 import cpu,old,engine
from price2 import test
def screen(d,k,w):
    s=inspect.getsource(try2.screen)
    assert s.count('45')==3
    s=s.replace('45','44')
    ctx=try2.__dict__.copy()
    ctx['products']=lambda _:w
    exec(s,ctx)
    x=ctx['screen'](d,k,0,len(w))
    return x
def source():
    s=wide.source()
    assert s.count(b'45')==7 and s.count(b'83')==1
    return s.replace(b'45',b'44').replace(b'-83,',b'-84,')
def dic(data):
    return json.dumps(data,separators=(',',':')).encode()
def setfile(name,data):
    f=P/name
    if '--record'in sys.argv:
        assert not f.exists()
        f.write_bytes(gzip.compress(dic(data),mtime=0))
    else:
        a=json.load(gzip.open(f))
        assert dic(a['checked'])==dic(data['checked'])
def pre(d,k):
    t=cpu()
    c=clusters(k)[:7]
    x=screen(d,k,[int(r[0],16)for r in c])
    p=test.screen67(try2.inp(d,k,x))
    from math import comb
    stats=[]
    for i,r in enumerate(c):
        h,a=engine.prepare_input(p,[i])
        score=[44-sum(v[6:10])for j,v in a.items()]
        stats.append([i,r[1],len(r[-1]),len(a),max(score,default=0),sum(comb(v+4,4)for v in score)])
    setfile(f'price{k}.gz',dict(checked=dict(c=c,inp=x,stats=stats),cpu=cpu()-t))
    print(k,stats,cpu()-t,flush=True)
def decision(d,k,idx,cap=40):
    r=json.load(gzip.open(P/f'price{k}.gz'))['checked']
    p=test.screen67(try2.inp(d,k,r['inp']))
    h,a=engine.prepare_input(p,[idx])
    ids=sorted(a,key=lambda j:p[0][j][:4])
    v=old.measure(d,h,a,ids,750000000,cap,idx)
    if not v['checked']['rc']:
        v['checked']['source_sha256']=hashlib.sha256(source()).hexdigest()
        setfile(f'w{k}-{idx}.gz',v)
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as tmp:
        d=Path(tmp)
        q=[x for x in sys.argv[1:]if x!='--record']
        if q==['pre']:
            for k in (2,7):pre(d,k)
        else:
            old.compile(d,source())
            for a in q:decision(d,*map(int,a.split('-')))
    print('total CPU',cpu())
