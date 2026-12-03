"""Verify inventories and logs without rebuilding the proofs."""
from bundle84 import *
import json
def read(f):return json.loads((D/f).read_bytes())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    if not __debug__:raise SystemExit('Do not disable assertions')
    lock=read('release-files.json')
    for name,p in lock.items():assert sha(D/name)==p,name
    prev=read('../phase83/lean-all.json')['modules']
    mods=read('lean-all.json')['modules']
    assert len(mods)==len(prev)+len(MAIN+MORE)
    for r in mods.values():assert r['exit_code']==0 and 'sorryAx' not in str(r)
    for k in prev:assert mods[k]['sha']==prev[k]['sha']
    for k in MAIN+MORE:
        m=Path(k).stem;assert mods[m]['sha']==lock[k+'.lean']
        if m!='Split84':assert 'Lean.ofReduceBool' not in str(mods[m])
    one=read('lean-main.json')
    assert (D/'Standalone.lean').read_bytes()==assemble()
    assert one['sha256']==lock['Standalone.lean'] and one['exit_code']==0
    assert one['axioms']==["'"+s+"' depends on axioms: "+("[propext]" if s=="Nine84.classify" else "[propext, Quot.sound]" if s in ("Nine84.square","One84.someFirst")else "[propext, Classical.choice, Quot.sound]") for s in SHOW]
    jobs=read('checks.json')
    assert len(jobs)==12
    for row in jobs:
        assert not row['exit_code'] and row['script_sha256']==sha(D.parent/row['command'][0])
    for k in ['flat','rest','flat9']:
        a=read(k+'/audit.json')['checked'][0]
        rows=read(k+'/field.json')['rows']
        assert sum(r['words'] for r in rows)==a['terminal']
        assert sum(r['masks'] for r in rows)==a['roles']
        for r in rows:
            tail,deep=r['tail'],r.get('deep',[])
            assert [(i,len(u))for i,*u in tail]==[(i,n)for i,n,_ in deep]
    # Match the finite table in the paper to both kinds of receipts.
    def row(k):
        r=read(k+'/audit.json')['checked'][0]
        return [r['terminal'],r['roles']]
    def two(i,p):
        s=jobs[i]['stdout'].splitlines()
        return [sum(int(z.split()[j+p])for z in s)for j in [0,1]]
    c=jobs[8]['stdout'].splitlines()[0].split()
    rows=[two(5,1),row('flat'),row('rest'),two(6,1),two(7,0),[int(c[1]),int(c[3])],row('flat9')]
    tex=(D/'paper.tex').read_text(encoding='utf8')
    for a,b in rows:assert f'&{a:,}&{b:,}'in tex
    sums=[sum(x)for x in zip(*rows)]
    print(*sums,'terminal entries and roles')
    print(len(lock),'pinned files,',len(mods),'clean modules,',len(jobs),'controls')
if __name__=='__main__':run()
