"""Verify public accounting and optionally all inherited pins. No search."""
import hashlib,json,sys,gzip
from pathlib import Path
import bundle91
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
    s=bundle91.assemble()
    assert s==(d/'Standalone.lean').read_bytes()
    core=read('lean-main.json');mods=read('lean-all.json')['modules']
    assert sha(s)==core['sha256'] and core['exit_code']==0
    for n in bundle91.MAIN+bundle91.MORE:
        v=mods[Path(n).name];assert v['sha']==sha((d/(n+'.lean')).read_bytes()) and v['exit_code']==0
    assert len(core['axioms'])==len(bundle91.SHOW)
    assert len(mods)==401 and all('sorryAx' not in t for t in core['axioms'])
    m=read('mix3/index.json')
    assert len(m['groups'])==64 and sum(s['count']for s in m['groups'])==679
    assert sha((d/'mix3/proof.zip').read_bytes())==m['archive']
    a=read('base2/totals.json')
    assert sum(t['remaining_sum']for t in a.values())==95071
    for j,n,bad in [('2',101003,31+215),('7',63234,26+384)]:
        b=a[j]
        assert sum(b['remaining'])==b['remaining_sum']==n-bad-b['product']-sum(b['extra'])
    import small
    print(small.main())
    print(len(mods),'modules,',len(core['axioms']),'axiom prints. This checks bookkeeping only.')
if __name__=='__main__':main()
