"""Verify inventories and logs without rebuilding the proofs."""
from bundle88 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase87/lean-all.json')['modules']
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
    import ast
    jobs=ast.literal_eval((D/'cold.py').read_text().split('JOBS=')[1].splitlines()[0])
    for row,job in zip(read('cold.json'),jobs,strict=True):
        assert not row['exit_code'] and row['script_sha256']==sha(D/job.split()[0])==sha(D.parent/row['command'][0])
    x=read('q4/summary.json')
    assert not x['open'] and x['totals']['classes_closed']==184 and x['totals']['ids']==375257
    x=read('q6/verified.json')['summary']
    assert x['open']==0 and x['arrays']==994923 and x['closed_labels']==281
    for k,t,n in [('whole.json',172,3),('decision.json',1626,6)]:
        t0=read(k)
        assert t0['Q3']==t and [r['result']for r in t0['runs']]==['UNKNOWN']*n
    assert sum(r['charts']for r in read('arms/check.json')['coverage'].values())==6434403
    for p in (2,3):
        z=read(f'zero/p{p}.json')
        assert z['status']=='UNSAT' and z['proof_bytes']==(D/f'zero/p{p}.drat.gz').stat().st_size
    print(len(lock),'files',len(mods),'modules',len(SHOW),'kernel theorems')
if __name__=='__main__':run()
