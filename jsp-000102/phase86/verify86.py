"""Verify inventories and logs without rebuilding the proofs."""
from bundle86 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase85/lean-all.json')['modules']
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
    assert len(read('checks.json'))==13 and len(read('cold.json'))==3
    for row in read('checks.json')+read('cold.json'):
        assert not row['exit_code'] and row['script_sha256']==sha(D.parent/row['command'][0])
    assert read('batch/summary.json')['far']==read('batch/summary.json')['pairs']==0
    assert len(read('whole.json')['runs'])==3
    import gzip
    gz=lambda name:json.load(gzip.open(D/name))
    assert len(gz('small/verified.gz')['checked'])==123
    assert read('decision.json')['Q3']==1626
    assert len(read('decision.json')['runs'])==6
    print(len(lock),'files',len(mods),'modules',len(SHOW),'kernel theorems')
if __name__=='__main__':run()
