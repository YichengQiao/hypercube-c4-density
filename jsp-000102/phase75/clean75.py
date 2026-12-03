"""Source-only Lean 4.19 build. The main proofs import just Std and each other."""
import argparse,json,sys,shutil,subprocess
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parent
sys.path.insert(0,str(J/'phase74'))
import clean74
from compile71 import unpack,build,put,digest
MAIN=['Core75','Fold75','Degree75','Balance75','Bound75','Gauge75','Witness75','Repair75','Exact75','Sites75','Deletion75']
EXTRA=['Facet75','global/Strict75','Link75','construct/Arm75','Original75','Model75']
def run(o):
    exe=str(Path(shutil.which(o.lean)).resolve())
    version=subprocess.check_output([exe,'--version'],text=True).strip()
    assert '4.19.0,' in version and '6caaee842e94' in version
    w=o.directory.resolve()
    w.mkdir()
    known={}
    if o.full:
        pre=json.loads((J/'phase74/lean-clean.json').read_bytes())
        assert unpack(w,J/'phase70/lean-source.tar.xz')==pre['archive_inputs']
        for path in clean74.clean73.NAMES+clean74.last73.EXTRA+['../phase74/'+z for z in clean74.NAMES+['Profile74']]:
            p=J/'phase73'/(path+'.lean');put(w/p.name,p.read_bytes())
        known={k:v['sha'] for k,v in pre['modules'].items()}
    groups=MAIN+(EXTRA if o.full else [])
    for path in groups:
        p=D/(path+'.lean')
        put(w/p.name,p.read_bytes());known[p.stem]=digest(p.read_bytes())
    receipt=dict(version=version,modules={})
    logs=receipt['modules']
    def visit(name):
        if name in logs or name.split('.')[0] in ['Init','Std','Lean']:return
        raw=(w/(name+'.lean')).read_bytes()
        assert digest(raw)==known[name]
        for line in raw.decode('utf-8').splitlines():
            if line.startswith('import '):visit(line.split()[1])
        r=logs[name]=dict(sha=digest(raw),**build(exe,w,name))
        assert 'sorryAx' not in str(r)
        if name in MAIN: assert 'Lean.ofReduceBool' not in str(r)
        print(name,r['cpu_s'],flush=True)
        with (w/'log.jsonl').open('ab')as f:f.write((json.dumps([name,r])+'\n').encode())
    for name in groups:visit(Path(name).name)
    receipt['cpu_s']=round(sum(r['cpu_s']for r in logs.values()),3)
    o.receipt.write_bytes((json.dumps(receipt,indent=1)+'\n').encode())
    print(len(logs),receipt['cpu_s'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    p.add_argument('--receipt',required=True,type=Path)
    p.add_argument('--lean',default='lean')
    p.add_argument('--full',action='store_true')
    run(p.parse_args())
