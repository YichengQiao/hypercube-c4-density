"""Fast ledger check. Full option repeats the pricing and all credited workers."""
from covers92 import *
from hashlib import sha256
def sha(data):return sha256(data).hexdigest()
def summary(d,k,full=False):
    f=P/f'price{k}.gz'
    r=json.load(gzip.open(f))
    x=r['checked']
    candidates=clusters(k)
    assert x['c']==candidates[:7] and [int(q,16)for q,_,_ in x['c']]==x['inp']['F']
    p=test.screen67(try2.inp(d,k,x['inp']))
    if full:pre(d,k)
    checked={}
    costs=[]
    for j in range(len(x['c'])):
        path=P/f'w{k}-{j}.gz'
        if not path.exists():continue
        v=json.load(gzip.open(path))
        z=v['checked']
        assert z['source_sha256']==sha(source()) and not z['rc']
        h,a=engine.prepare_input(p,[j])
        ids=sorted(a,key=lambda j:p[0][j][:4])
        raw=' '.join(map(str,[*h,len(ids),*(t for b in ids for t in a[b])])).encode()
        assert sha(raw)==z['input_sha256']
        assert [b[0]for b in z['rows']]==ids and all(not b[-1]and b[-2]<=z['limit']for b in z['rows'])
        checked[j]=len(ids)
        costs.append([j,sum(b[-2]for b in z['rows']),v['cpu'],v['peak_kib']])
        if full:decision(d,k,j,200)
    X=selected(k)
    links=json.load(gzip.open(P/f'links{k}.gz'))['checked']
    validate(X,x['inp']['F'],links)
    done={i for a,i,*_ in links if a in checked}
    old=json.loads((B/'totals.json').read_text())[str(k)]
    by=[sum(i in done and d==n for i,d,f in X) for n in(0,2,4)]
    left=[x-y for x,y in zip(old['remaining'],by)]
    return dict(price_sha=sha(f.read_bytes()),screen_cpu=r['cpu'],checked=checked,costs=costs,by=by,left=left,done=sorted(done))
def main():
    full='--full'in sys.argv
    if full:assert '--record'not in sys.argv
    with tempfile.TemporaryDirectory()as tmp:
        d=Path(tmp)
        if full:old.compile(d,source())
        out={k:summary(d,k,full)for k in(2,7)}
    f=P/'tally.json'
    s=json.dumps(out,indent=1)+'\n'
    if '--record'in sys.argv:
        assert not f.exists()
        f.write_text(s)
    else:assert f.read_text()==s
    for k,x in out.items():print(k,x['by'],x['left'],sum(x['checked'].values()),sum(r[2] for r in x['costs']))
    print('cpu',cpu())
if __name__=='__main__':
    if not __debug__:raise ValueError
    main()
