"""Verify pinned file hashes, build records and control script versions."""
from clean75 import D,MAIN,EXTRA,digest,json
def read(p):return json.loads((D/p).read_bytes())
def run():
    lock=read('release-files.json')
    for name,value in lock.items():assert digest((D/name).read_bytes())==value,name
    prev=read('../phase74/lean-clean.json')['modules']
    for file,mods,count in [('lean-main.json',MAIN,11),('lean-all.json',MAIN+EXTRA,155)]:
        info=read(file);table=info['modules']
        assert len(table)==count
        for m,r in table.items():
            assert not r['exit_code'] and 'sorryAx' not in str(r)
            if m in MAIN or m=='Original75':assert 'Lean.ofReduceBool' not in str(r)
            if m in prev:assert r['sha']==prev[m]['sha']
        for x in mods:assert table[x.rsplit('/',1)[-1]]['sha']==lock[x+'.lean']
        print(file,len(table),info['cpu_s'],table['Deletion75']['axioms'])
    checks=read('checks.json')
    assert len(checks)==15
    for job in checks:
        assert job['exit_code']==0 and digest((D.parent/job['command'][0]).read_bytes())==job['script_sha256']
    assert read('near/ledger.json')['checked']=={'m':[507,15968378,955342,0],'b':[802,14101793,755972,0]}
    formula=read('decision.json')['cases'][0]
    assert formula['formula']['parent_sha256']==read('global/forest.json')['checked']['formula']['sha256']
    assert [v['answer']for v in formula['runs']]==['UNKNOWN']*2
    print(len(lock),'SHA-256 locks and',len(checks),'recorded controls')
if __name__=='__main__':run()
