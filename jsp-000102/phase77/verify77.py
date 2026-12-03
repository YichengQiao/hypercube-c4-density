"""Verify inventories and logs without rebuilding the proofs."""
from bundle77 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase76/lean-all.json')['modules']
    mods=read('lean-all.json')['modules']
    assert len(mods)==len(prev)+len(MAIN+MORE)
    for r in mods.values():assert r['exit_code']==0 and 'sorryAx' not in str(r)
    for k in prev:assert mods[k]['sha']==prev[k]['sha']
    for k in MAIN+MORE:
        m=Path(k).stem;assert mods[m]['sha']==lock[k+'.lean']
        if m not in ('Example77','Facet77'):assert 'Lean.ofReduceBool' not in str(mods[m])
    one=read('lean-main.json')
    assert (D/'Standalone.lean').read_bytes()==assemble()
    assert one['sha256']==lock['Standalone.lean'] and one['exit_code']==0
    assert one['axioms']==["'"+s+"' depends on axioms: [propext, Classical.choice, Quot.sound]"for s in SHOW]
    jobs=read('checks.json')
    assert len(jobs)==14
    for r in jobs:assert r['exit_code']==0 and sha(D.parent/r['command'][0])==r['script_sha256']
    assert [v['answer']for v in read('decision.json')['cases'][0]['runs']]==['UNKNOWN']*2
    assert (D/'extend/source.txt').read_text().strip()==(D/'both.txt').read_text().splitlines()[-1]
    print(len(lock),'SHA-256 digests verified',len(mods),'modules',len(jobs),'controls')
if __name__=='__main__':run()
