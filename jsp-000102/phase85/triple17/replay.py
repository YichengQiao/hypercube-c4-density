"""Regenerate D57 v3 zero-column proof. --scalar swaps in uncompressed tables."""
from gap import *
import tempfile,gzip,shutil
def summary():
    def read(k):return json.loads((D/(k+'.json')).read_bytes())['checked']
    assert read('geo')[1]==102148 and read('key')[2]==cuts[-1]
    rows=ids(1);rest=ids(2)
    for k in range(len(cuts)-1):
        s=read(f'gap0-{k}')
        assert s[0]==cuts[k+1]-cuts[k] and set(s[-1])<=set(range(cuts[k],cuts[k+1]))
    assert read('gap1-0')[0]==len(rows) and set(rest)<=set(rows)
    assert len(rows)==5943 and len(rest)==862 and read('field0')[0]==rest
    blocks=read('field0')[1];left={}
    j=0
    for i,n,m,h,st,tails in blocks:
        assert i==j and sum(len(row)-1 for row in tails)==st[2]
        for q,*ms in tails:assert q in rest[i:i+n];left[q]=ms
        j+=n
    assert j==len(rest)
    old=set(left)
    for cfg,n,nodes,h,new in read('later'):
        assert n==len(old) and set(new)<=old
        old=set(new)
    want={(i,m)for i in old for m in left[i]}
    ps=json.load(gzip.open(D/'proofs.gz'))['checked']
    vs=json.load(gzip.open(D/'verified.gz'))['checked']
    assert len(ps)==len(vs)==len(want)==26 and {(q['idx'],q['role'])for q in ps}==want
    for p,v in zip(ps,vs,strict=True):
        assert {k:p[k]for k in v if k!='drat'}=={k:v[k]for k in v if k!='drat'}
        assert sha(p['drat'].encode())==v['drat']
    print('orbits',cuts[-1],len(rows),len(rest),len(left),len(old),'checked proofs',len(ps))
def replay(t):
    def call(f,*x):sp.run([sys.executable,'-B',D/(f+'.py'),str(t),*map(str,x)],check=True)
    call('geo');call('key')
    if '--last'not in sys.argv:
        call('gap','make');call('pack');call('audit')
        if '--scalar'in sys.argv:shutil.copyfile(t/'gap',t/'pack')
        for k in range(len(cuts)-1):call('gap',0,k)
        call('gap',1,0);call('field17','make');call('field17',0,len(ids(2)),2)
        call('later')
    call('proof')
if __name__=='__main__':
    if not __debug__:raise ValueError
    if '--summary'not in sys.argv:
        with tempfile.TemporaryDirectory()as td:replay(Path(td))
    summary()
