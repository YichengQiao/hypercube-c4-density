"""Audit the archived evidence. This script does not replace compiling Lean."""
import hashlib,json
from build76 import D,MAIN,EXTRA
from last76 import MORE
from standalone import assemble
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def read(f):return json.loads((D/f).read_bytes())
def verify():
    lock=read('release-files.json')
    for f,h in lock.items():assert sha(D/f)==h,f
    old=read('../phase75/lean-all.json')['modules']
    allmod=read('lean-all.json')['modules']
    assert len(allmod)==len(old)+len(MAIN+EXTRA+MORE)
    for n,r in old.items():assert allmod[n]['sha']==r['sha'],n
    for n in MAIN+EXTRA+MORE:
        m=n.split('/')[-1]
        assert allmod[m]['sha']==lock[n+'.lean']
        if m not in ('Outside76','Facet76','Certificate','DirectionProfile'):assert 'Lean.ofReduceBool' not in str(allmod[m])
    for r in allmod.values():assert r['exit_code']==0 and 'sorryAx' not in str(r)
    a=read('lean-main.json')
    assert (D/'Standalone.lean').read_bytes()==assemble()
    assert a['sha256']==lock['Standalone.lean'] and a['exit_code']==0
    assert a['axioms']==allmod['Sharp76']['axioms']
    assert len(a['axioms'])==2 and all('[propext, Classical.choice, Quot.sound]' in v for v in a['axioms'])
    controls=read('checks.json')
    assert len(controls)==7
    for r in controls:
        assert not r['exit_code'] and sha(D.parent/r['command'][0])==r['script_sha256']
    runs=read('decision.json')['cases'][0]['runs']
    assert [r['answer'] for r in runs]==['UNKNOWN','UNKNOWN']
    print(len(lock),'locked files',len(allmod),'modules',a['axioms'])
if __name__=='__main__':verify()
