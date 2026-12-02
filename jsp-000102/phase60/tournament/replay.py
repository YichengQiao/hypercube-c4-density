"""Cold replay using Python 3 and Lean 4.19.0; all olean files go into a temporary directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
PRIOR = ['Dense59','Triangle59','DenseTriangle59','TournamentSlots59','Tournament59','Global59','Unique59']
NEW = ['Tournament60','Facet60']

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--global-dir',type=Path,default=HERE.parents[1]/'phase59/global')
    ap.add_argument('--record',action='store_true')
    args=ap.parse_args()
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    assert 'version 4.19.0' in version
    # Import only the prior release's portable process meter if it is available.
    if (args.global_dir/'lean_replay.py').exists():
        sys.path.insert(0,str(args.global_dir))
        from lean_replay import measurements
    else:
        measurements=lambda _p,w: {'wall_seconds':round(w,4)}
    proofs={}
    measure={}
    src={}
    source=lambda name: (args.global_dir if name in PRIOR else HERE)/(name+'.lean')
    with tempfile.TemporaryDirectory(prefix='pair60-') as tmp:
        env={**os.environ,'LEAN_PATH':tmp}
        for n in PRIOR+NEW:
            f=source(n)
            src[n]=hashlib.sha256(f.read_text(encoding='utf-8').encode()).hexdigest()
            start=time.monotonic()
            p=subprocess.Popen([args.lean,'-j1','-DwarningAsError=true','-o',str(Path(tmp)/(n+'.olean')),f.name],
                cwd=f.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
            msg=p.communicate()[0].strip()
            if p.returncode or 'sorryAx' in msg or 'ofReduceBool' in msg:raise RuntimeError(msg)
            measure[n]=measurements(p,time.monotonic()-start)
            if n in NEW: proofs[n]=msg
    assert 'Tournament60.physicalTables' in proofs['Tournament60'] and 'Facet60.physicalRows' in proofs['Facet60']
    result={'lean':version,'lf_source_sha256':src,'remaining_axioms':proofs}
    wall={}
    for name in ('sieve','audit'):
        start=time.monotonic()
        p=subprocess.run([sys.executable,'-B',str(HERE/(name+'.py'))],check=True,text=True,stdout=subprocess.PIPE)
        wall[name]={'wall_seconds':round(time.monotonic()-start,4),'stdout':p.stdout.strip()}
        print(p.stdout.strip())
    record=HERE/'cold.json'
    if args.record:
        record.write_text(json.dumps({'verified':result,'modules':measure,'physical':wall},indent=2)+'\n')
    else:
        frozen=json.loads(record.read_text())['verified']
        assert result['lf_source_sha256']==frozen['lf_source_sha256'] and proofs==frozen['remaining_axioms']
    print('Pure Lean 4.19.0', len(PRIOR)+len(NEW), 'modules;', sum(v['wall_seconds'] for v in measure.values()),'wall seconds')
if __name__=='__main__':main()

