"""Check release bytes, proof-family seals and the stored or reproduced clean build."""
from pathlib import Path
import argparse, hashlib, json
D=Path(__file__).resolve().parent
def read(path):
    return json.loads(path.read_bytes())
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--built', type=Path)
    a=p.parse_args()
    seals=read(D/'release-files.json')
    for rel, expected in seals.items():
        assert sha(D/rel)==expected,rel
    ref=read(D/'lean-clean.json')
    data=read(a.built) if a.built else ref
    assert data['inputs']==ref['inputs']
    assert set(ref['modules'])==set(data['modules'])
    assert len(data['modules'])==555
    for name,s in data['modules'].items():
        assert s['exit_code']==0 and 'sorryAx' not in str(s['axioms'])
        assert s['sha']==ref['modules'][name]['sha']
    for group,s in read(D/'emit.json').items():
        assert data['inputs'][group]==s['inputs']
    for name in ['Paper71','Light71','Bounds71','column/Winner71','sites/Sites71','sites/Matches71']:
        f=D/(name+'.lean')
        assert sha(f)==data['modules'][f.stem]['sha']
    native=read(D/'native.json')
    assert len(native)==12 and all(r['exit_code']==0 for r in native)
    for r in native:
        assert sha(D.parent/r['command'][0])==r['script_sha256']
    print(len(seals),'release hashes,',len(data['modules']),'Lean modules')
    print(*data['modules']['Paper71']['axioms'],sep='\n')
    print('CPU seconds, main Lean build', data['cpu_s'],'native replay', sum(s['cpu_s'] for s in native))
if __name__=='__main__':
    main()
