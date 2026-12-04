"""Verify public accounting and optionally all inherited pins. No search."""
import hashlib,json,sys,gzip
from pathlib import Path
import bundle92
d=Path(__file__).resolve().parent
def read(s):return json.loads((d/s).read_bytes())
def sha(v):return hashlib.sha256(v).hexdigest()
def checked(p):return json.load(gzip.open(p))['checked']
def checkpins():
    seen=set()
    def visit(p):
        if p in seen:return
        seen.add(p)
        for k,v in json.loads(p.read_bytes()).items():
            q=(p.parent/k).resolve()
            assert sha(q.read_bytes())==v,k
            if q.name=='release-files.json' and '--recursive'in sys.argv:visit(q)
    visit(d/'release-files.json')
def main():
    if not __debug__:raise RuntimeError()
    if '--unpinned'not in sys.argv:checkpins()
    s=bundle92.assemble()
    assert s==(d/'Standalone.lean').read_bytes()
    core=read('lean-main.json');mods=read('lean-all.json')['modules']
    assert sha(s)==core['sha256'] and core['exit_code']==0
    for n in bundle92.MAIN+bundle92.MORE:
        v=mods[Path(n).name];assert v['sha']==sha((d/(n+'.lean')).read_bytes()) and v['exit_code']==0
    assert len(core['axioms'])==len(bundle92.SHOW)
    assert len(mods)==415 and all('sorryAx' not in t for t in core['axioms'])
    for tag,ids,rows in [('three2',370,6455),('four1/2',267,512),('four1/3',749,4180),('four1/4',59,1036)]:
        path,_,k=tag.partition('/')
        p=d/path
        m=json.load(gzip.open(p/f'index{k}.json.gz'))if k else read('three2/index.json')
        assert not m.get('pending')
        assert len(m['groups'])==ids and sum(v['count']for v in m['groups'])==rows
        assert sha((p/f'proof{k}.zip').read_bytes())==m['archive']
        for n,h in m['sources'].items():assert sha((p/n).read_bytes())==h
    import audit15
    for tag in ('five15','flat15'):audit15.audit(tag,None,None)
    c=read('mixkernel/combined.json')
    assert c['source']==sha((d/'mixkernel/AllMix92.lean').read_bytes())
    print(len(mods),'modular builds,',len(core['axioms']),'axiom reports. Bookkeeping only.')
if __name__=='__main__':main()
