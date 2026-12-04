"""Check tracked data and match terminal bytes to both sets of decisions."""
import hashlib,json,sys,gzip
from pathlib import Path
import bundle89,roots89
d=Path(__file__).resolve().parent
def read(s):return json.loads((d/s).read_bytes())
def sha(v):return hashlib.sha256(v).hexdigest()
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
    s=bundle89.assemble()
    assert s==(d/'Standalone.lean').read_bytes() and roots89.data()==(d/'Roots89.lean').read_bytes()
    core=read('lean-main.json');mods=read('lean-all.json')['modules']
    assert sha(s)==core['sha256'] and core['exit_code']==0
    for n in bundle89.MAIN+bundle89.MORE:
        v=mods[Path(n).name];assert v['sha']==sha((d/(n+'.lean')).read_bytes()) and v['exit_code']==0
    assert len(core['axioms'])==len(bundle89.SHOW)
    for n,v in zip(bundle89.SHOW,core['axioms']):
        assert ("'"+n+"'")in v and 'sorry' not in v and 'ofReduceBool' not in v
    primary={k:v['seeds'] for k,v in read('optimal/verified.json')['checked'].items() if k in ('10','11','20','21')}
    secondary=read('words.json')['rows']
    R=read('six/verified.json')['checked']
    primary['six']=R['zero']
    secondary['six']=read('sixwords.json')['checked']
    for k,v in read('extra65.json')['checked'].items():primary[k]=R[k];secondary[k]=v
    assert primary.keys()==secondary.keys() and len(primary)==9
    for k,r in primary.items():
        q=secondary[k];b=gzip.decompress((d/'words'/(k+'.gz')).read_bytes())
        assert r['sha256']==q['sha256']==sha(b)and r['rows']==q['rows']==b.count(b'\n')
        assert q.get('remaining',q.get('unresolved'))==0
    assert sum(v['rows'] for v in primary.values())==995243
    print(len(mods),'modules',len(core['axioms']),'printed theorems',len(primary),'streams',995243,'physical rows')
if __name__=='__main__': main()
