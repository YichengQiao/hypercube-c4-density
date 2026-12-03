"""Verify inventories and logs without rebuilding the proofs."""
from bundle81 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase80/lean-all.json')['modules']
    mods=read('lean-all.json')['modules']
    assert len(mods)==len(prev)+len(MAIN+MORE)
    for r in mods.values():assert r['exit_code']==0 and 'sorryAx' not in str(r)
    for k in prev:assert mods[k]['sha']==prev[k]['sha']
    for k in MAIN+MORE:
        m=Path(k).stem;assert mods[m]['sha']==lock[k+'.lean']
        if m not in ('Sharp81','Q481'):assert 'Lean.ofReduceBool' not in str(mods[m])
    one=read('lean-main.json')
    assert (D/'Standalone.lean').read_bytes()==assemble()
    assert one['sha256']==lock['Standalone.lean'] and one['exit_code']==0
    assert one['axioms']==["'"+s+"' depends on axioms: "+("[propext, Quot.sound]" if s=="Copy81.odd" else "[propext, Classical.choice, Quot.sound]") for s in SHOW]
    jobs=read('checks.json')
    assert len(jobs)==12
    for r in jobs:assert r['exit_code']==0 and sha(D.parent/r['command'][0])==r['script_sha256']
    assert [r['result']for r in read('decision.json')['runs']]==['UNKNOWN']*4
    q=read('q4/ledger.json')
    assert len(q['pending'])==10 and q['counts'][-3:]==[5513645,359454,0]
    assert not read('axis/checked.json')['retained'] and not read('eleven/checked.json')['data']['live']
    for r in read('five/physical.json').values():assert all(not z['retained']for z in r['deep'])
    for f,n,a in [('history',50911,9948902),('flat',485576,82094723)]:
        parts=read(f+'/field.json')['rows']
        assert [r['start']for r in parts]==list(range(0,n,5000))
        assert sum(r['words']for r in parts)==n and sum(r['masks']for r in parts)==a
        for r in parts:
            assert [(t[0],len(t)-1)for t in r['tail']]==[(i,k)for i,k,u in r.get('deep',[])]
    assert read('seven/checked.json')['checked']['total']==[69265,12558879,36287,16,0]
    assert read('peel/judge.json')['checked']['total']==[65841,8809841,1963,1,0]
    assert len(read('seven/spins.json')['checked'])==16 and len(read('seven/flat-spins.json')['checked'])==2
    print(len(lock),'SHA-256 digests verified',len(mods),'modules',len(jobs),'controls')
if __name__=='__main__':run()
