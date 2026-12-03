"""Verify inventories and logs without rebuilding the proofs."""
from bundle80 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase79/lean-all.json')['modules']
    mods=read('lean-all.json')['modules']
    assert len(mods)==len(prev)+len(MAIN+MORE)
    for r in mods.values():assert r['exit_code']==0 and 'sorryAx' not in str(r)
    for k in prev:assert mods[k]['sha']==prev[k]['sha']
    for k in MAIN+MORE:
        m=Path(k).stem;assert mods[m]['sha']==lock[k+'.lean']
        if m not in ('Sharp80','Facet80'):assert 'Lean.ofReduceBool' not in str(mods[m])
    one=read('lean-main.json')
    assert (D/'Standalone.lean').read_bytes()==assemble()
    assert one['sha256']==lock['Standalone.lean'] and one['exit_code']==0
    assert one['axioms']==["'"+s+"' depends on axioms: "+("[propext, Quot.sound]" if s=="Ledger80.exclusion" else "[propext, Classical.choice, Quot.sound]") for s in SHOW]
    jobs=read('checks.json')
    assert len(jobs)==16
    for r in jobs:assert r['exit_code']==0 and sha(D.parent/r['command'][0])==r['script_sha256']
    assert [v['answer'] for v in read('branches.json')['runs']]==['UNKNOWN']*13
    assert [r['answer']for r in read('whole.json')['runs']]==['UNKNOWN']*2
    assert len(read('extra/ledger.json')['pending'])==11
    assert not read('three/checked.json')['retained']
    assert not any(t['live']for t in read('ledger/checked.json')['checked'].values())
    cop=read('copy/checked.json')
    assert cop['retained20']==len(cop['deep'])==1 and not cop['deep'][0]['retained60']
    for label,p in [('three','three/replay.txt'),('copy','copied.txt')]:
        assert json.loads((D/p).read_text().splitlines()[0])==read(label+'/checked.json')
    rows=[r[3:6]for r in read('prior/table.json')['15']['rows'] if r[:3]==[9,18,26] and r[3]>=4]
    assert len(rows)==27 and rows==read('split.json')['k_l_s']
    k=read('row491.json')['modules']
    q=read('kernel/lock.json')
    assert len(k)==32 and set(k)==set(q)
    for name,r in k.items():
        source=q[name]['source']
        folder=D/'kernel' if source.startswith('./')else D.parent
        assert r['sha256']==q[name]['sha256']==sha(folder/source)
        assert not any(s in r['output'] for s in ['sorryAx','Lean.ofReduceBool'])
    assert "canonical_orbit_excludes' depends on axioms: [propext, Classical.choice, Quot.sound]" in k['Chart491']['output']
    print(len(lock),'SHA-256 digests verified',len(mods),'modules',len(jobs),'controls')
if __name__=='__main__':run()
