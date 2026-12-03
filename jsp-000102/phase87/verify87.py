"""Verify inventories and logs without rebuilding the proofs."""
from bundle87 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase86/lean-all.json')['modules']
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
    cases=read('checks.json')
    assert len(cases)==10
    assert len(read('cold.json'))==13
    for row in cases+read('cold.json'):
        assert not row['exit_code'] and row['script_sha256']==sha(D.parent/row['command'][0])
    x=read('q1/summary.json')
    assert not x['open'] and x['totals']['classes_closed']==128 and x['totals']['ids']==159918
    x=read('q3/verified.json')['summary']
    assert x['open']==0 and x['arrays']==257754 and x['labels']==99
    assert read('whole.json')['Q3']==172 and [r['result']for r in read('whole.json')['runs']]==['UNKNOWN']*3
    assert sum(sum(v['facets'].values())for v in read('even/far.json')['checked'].values())==164237
    for f,n in (('arms',900703),('six',4012933)):
        rows=read(f+'/field.json')['rows']
        assert sum(r['words']for r in rows)==n and all(len(v)==3 for r in rows for v in r.get('deep',[]))
    print(len(lock),'files',len(mods),'modules',len(SHOW),'kernel theorems')
if __name__=='__main__':run()
