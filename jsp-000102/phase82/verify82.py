"""Verify inventories and logs without rebuilding the proofs."""
from bundle82 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase81/lean-all.json')['modules']
    mods=read('lean-all.json')['modules']
    assert len(mods)==len(prev)+len(MAIN+MORE)
    for r in mods.values():assert r['exit_code']==0 and 'sorryAx' not in str(r)
    for k in prev:assert mods[k]['sha']==prev[k]['sha']
    for k in MAIN+MORE:
        m=Path(k).stem;assert mods[m]['sha']==lock[k+'.lean']
        if m not in ('Example82','Forty82'):assert 'Lean.ofReduceBool' not in str(mods[m])
    one=read('lean-main.json')
    assert (D/'Standalone.lean').read_bytes()==assemble()
    assert one['sha256']==lock['Standalone.lean'] and one['exit_code']==0
    assert one['axioms']==["'"+s+"' depends on axioms: "+"[propext, Classical.choice, Quot.sound]" for s in SHOW]
    jobs=read('checks.json')
    assert len(jobs)==9
    for row in jobs:
        assert not row['exit_code'] and row['script_sha256']==sha(D.parent/row['command'][0])
    for a,k in zip(read('three/audit.json')['checked'],['unit','three']):
        rows=read(k+'/field.json')['rows']
        assert sum(r['words'] for r in rows)==a['terminal']
        assert sum(r['masks'] for r in rows)==a['roles']
        for r in rows:
            tail,deep=r['tail'],r.get('deep',[])
            assert [(i,len(u))for i,*u in tail]==[(i,n)for i,n,_ in deep]
    print(len(lock),'pinned files,',len(mods),'clean modules,',len(jobs),'controls')
if __name__=='__main__':run()
