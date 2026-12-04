from pathlib import Path
import sys,gzip,json
d=Path(__file__).resolve().parent
def read(name):
    p=d/name
    return json.load(gzip.open(p))if p.suffix=='.gz'else json.loads(p.read_bytes())
def get(key):
    return sorted(d.glob(key+'*.gz'),key=lambda p:int(p.stem[len(key):].split('-')[0]))
def audit():
    g=read('groups.json')['checked']
    assert g==read('control.json')['checked']
    total=read('bank.json')['checked'][0][-1][-1];i=0
    tested=deep=nodes=0;cpu=sum(read(s+'.json')['cpu']for s in ('bank','groups','control'))
    for p in get('isolated'):
        obj=read(p);cpu+=obj['cpu']
        for j,n,rounds in obj['checked']:
            assert i==j and 0<n<=16384
            i+=n
            assert len(rounds)==1+bool(rounds[0][-1]) and not rounds[-1][-1]
            tested+=rounds[0][1];nodes+=sum(q[2]for q in rounds)
            if len(rounds)>1:
                assert len(rounds[0][-1])==rounds[1][0] and sum(v[1]for v in rounds[0][-1])==rounds[1][1]
                deep+=rounds[1][1]
    assert i==total
    iso=[i,tested,deep,nodes]
    i=m=nodes=retries=0;a=[0]*4
    for p in get('touch'):
        obj=read(p);cpu+=obj['cpu']
        for j,n,v,dig,q in obj['checked']:
            assert j==i and 0<n<=8192
            i+=n;b=0
            a=[x+y for x,y in zip(a,v,strict=True)]
            for k,l,h,tail in q:
                assert k==b and not h[3]and not tail and 0<l<=16384
                b+=l;m+=h[1];nodes+=h[2]
            assert b==v[-1]
    assert i==g[0][-2]and a[0]==g[0][-1]
    return dict(isolated=iso,touch=[i,a,m,nodes],cpu=cpu)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    r=audit();print(r)
    if '--record'in sys.argv:(d/'ledger.json').write_text(json.dumps(r,indent=2)+'\n')
    else:assert read('ledger.json')==r
