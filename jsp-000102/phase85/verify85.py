"""Verify inventories and logs without rebuilding the proofs."""
from bundle85 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase84/lean-all.json')['modules']
    mods=read('lean-all.json')['modules']
    assert len(mods)==len(prev)+len(MAIN+MORE)
    for r in mods.values():assert r['exit_code']==0 and 'sorryAx' not in str(r)
    for k in prev:assert mods[k]['sha']==prev[k]['sha']
    for k in MAIN+MORE:
        m=Path(k).stem;assert mods[m]['sha']==lock[k+'.lean']
        assert 'Lean.ofReduceBool' not in str(mods[m])
    one=read('lean-main.json')
    assert (D/'Standalone.lean').read_bytes()==assemble()
    assert one['sha256']==lock['Standalone.lean'] and one['exit_code']==0
    assert len(one['axioms'])==len(SHOW)
    for n,s in zip(SHOW,one['axioms'],strict=True):
        a,b=s.split(' depends on axioms: ')
        assert a=="'"+n+"'" and b in ('[propext]','[propext, Quot.sound]','[propext, Classical.choice, Quot.sound]')
    for fname,size in [('checks.json',11),('cold-A.json',5),('cold-related.json',2)]:
        jobs=read(fname)
        assert len(jobs)==size
        for row in jobs:assert not row['exit_code'] and row['script_sha256']==sha(D.parent/row['command'][0])
    for k,n in [('unit',33887),('three',3116837),('loss',2712),('top',822027)]:
        rows=read(k+'/field.json')['rows']
        assert sum(r['words'] for r in rows)==n
        if k in ('unit','three'):
            a=read(k+'/audit.json')['checked'][0]
            assert n==a['terminal'] and sum(r['masks']for r in rows)==a['roles']
        for r in rows:
            tail,deep=r['tail'],r.get('deep',[])
            assert [(i,len(u))for i,*u in tail]==[(i,n)for i,n,_ in deep]
    import gzip
    gz=lambda name:json.load(gzip.open(D/name))
    assert len(gz('one/verified.gz')['checked'])==196
    assert len(gz('components.json.gz')['checked']['components'])==19
    assert read('decision.json')['Q3']==1626
    print(len(lock),'checked files',len(mods),'modules',len(SHOW),'kernel theorems')
if __name__=='__main__':run()
