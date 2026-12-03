"""Verify inventories and logs without rebuilding the proofs."""
from bundle83 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase82/lean-all.json')['modules']
    mods=read('lean-all.json')['modules']
    assert len(mods)==len(prev)+len(MAIN+MORE)
    for r in mods.values():assert r['exit_code']==0 and 'sorryAx' not in str(r)
    for k in prev:assert mods[k]['sha']==prev[k]['sha']
    for k in MAIN+MORE:
        m=Path(k).stem;assert mods[m]['sha']==lock[k+'.lean']
        if m!='Five83':assert 'Lean.ofReduceBool' not in str(mods[m])
    one=read('lean-main.json')
    assert (D/'Standalone.lean').read_bytes()==assemble()
    assert one['sha256']==lock['Standalone.lean'] and one['exit_code']==0
    assert one['axioms']==["'"+s+"' depends on axioms: "+("[propext, Quot.sound]" if s in ("Loss83.tied","Minima83.five","Alone83.isolated")else "[propext, Classical.choice, Quot.sound]") for s in SHOW]
    allrows=read('cpu-far.json')['rows'] + (read('cpu-early.json')['rows'] if (D/'cpu-early.json').exists()else [])
    import gzip,ast,re
    keys=[(r["case"],r.get("k",0)) for r in allrows]
    expected=[(a,k) for a,k,_,_,n,*_ in read("loose/ledger.json") if n]
    assert sorted(keys)==sorted(expected) and len(expected)==8
    for r in allrows:
        ref=D/('loose/o%d-%d.json.gz'%(r['case'],r.get('k',0)))
        report=json.loads(gzip.decompress(ref.read_bytes()))["checked"]
        fields=[ast.literal_eval(s)for s in re.findall(r'\[[0-9, ]+\]',r["output"])]
        assert fields[-2:]==[report["physical"],report["totals"]] and report['totals'][-1]==0
        assert r['digest']==sha(D/('loose/o%d-%d.json.gz'%(r['case'],r.get('k',0))))
    jobs=read('checks.json')
    assert len(jobs)==8
    for row in jobs:
        assert not row['exit_code'] and row['script_sha256']==sha(D.parent/row['command'][0])
    for k in ['nested','six']:
        a=read(k+'/audit.json')['checked'][0]
        rows=read(k+'/field.json')['rows']
        assert sum(r['words'] for r in rows)==a['terminal']
        assert sum(r['masks'] for r in rows)==a['roles']
        for r in rows:
            tail,deep=r['tail'],r.get('deep',[])
            assert [(i,len(u))for i,*u in tail]==[(i,n)for i,n,_ in deep]
    print(len(lock),'pinned files,',len(mods),'clean modules,',len(jobs),'controls')
if __name__=='__main__':run()
