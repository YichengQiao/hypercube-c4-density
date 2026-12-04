"""Verify public accounting and optionally all inherited pins. No search."""
import hashlib,json,sys,gzip
from pathlib import Path
import bundle90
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
    s=bundle90.assemble()
    assert s==(d/'Standalone.lean').read_bytes()
    core=read('lean-main.json');mods=read('lean-all.json')['modules']
    assert sha(s)==core['sha256'] and core['exit_code']==0
    for n in bundle90.MAIN+bundle90.MORE:
        v=mods[Path(n).name];assert v['sha']==sha((d/(n+'.lean')).read_bytes()) and v['exit_code']==0
    for n,v in zip(bundle90.SHOW,core['axioms'],strict=True):
        assert ("'"+n+"'")in v and 'sorry' not in v and 'ofReduceBool' not in v
    flat=[checked(k)[1] for k in sorted((d/'flat').glob('m*a*.gz'))]
    assert len(flat)==57
    one=[v for n in range(2,8)for b,v in checked(d/'one'/('dens%d.gz'%n))]
    for rows,a,b in [(flat,416308,27296),(one,164844,27526),([checked(d/'multi/large.gz')],10560,5224)]:
        c=r=0
        for row in rows:
            end=0
            for i,n,u,v in row:
                assert end==i and not u[3] and not v
                end+=n;c+=n;r+=u[1]
        assert (c,r)==(a,b)
        print(c,r)
    raw=gzip.decompress((d/'multi/charts.gz').read_bytes())
    h=read('multi/scalar.json')['checked']
    assert len(raw.splitlines())==h['charts']==10560 and sha(raw)==h['input']==read('multi/large.json')['checked'][1]
    assert h['remaining']==0 and h['fresh_masks']==367442 and h['reference_roles']==5224
    assert read('fullA.json')['runs'][0]['result']=='UNKNOWN'
    print('Accounting matches. These checks do not replay the geometry or propagation.')
if __name__=='__main__':main()
