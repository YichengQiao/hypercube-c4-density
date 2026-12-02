"""Replay the two physical enumerations, the projection control and the requested optional checks."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
def native(cxx,record):
    import resource
    def used():return sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2])
    before=used()
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'ideals'
        subprocess.run([cxx,'-std=c++20','-O2',str(HERE/'six.cpp'),'-o',exe],check=True)
        after=used()
        result=subprocess.check_output([exe],text=True)
        rows=[[int(a),int(b),int(c),h] for a,b,c,h in (line.split() for line in result.splitlines())]
        assert len(rows)==41
        maximum=max(rows[n][2]+rows[40-n][2] for n in range(41) if rows[n][1] and rows[40-n][1])
        assert maximum==47
        ans={'rows':rows,'maximum':maximum}
        out=HERE/'six.json'
        if record:out.write_text(json.dumps({'checked':ans,'build_cpu':after-before,'search_cpu':used()-after},indent=2)+'\n')
        else:assert ans==json.loads(out.read_bytes())['checked']
        print('Q6 downset pair incidences at most',maximum,'build/search CPU',round(after-before,4),round(used()-after,4))
def kernel(lean,record):
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0' in version
    rows={};seconds={}
    with tempfile.TemporaryDirectory() as d:
        for m in ('Boundary61','Rank61'):
            t=time.monotonic()
            p=subprocess.run([lean,'-j1','-DwarningAsError=true','-o',str(Path(d)/(m+'.olean')),m+'.lean'],
                             cwd=HERE,env={**os.environ,'LEAN_PATH':d},check=True,capture_output=True,text=True,encoding='utf8')
            assert 'sorryAx' not in p.stdout and 'ofReduceBool' not in p.stdout
            seconds[m]=round(time.monotonic()-t,4)
            rows[m]=[hashlib.sha256((HERE/(m+'.lean')).read_text(encoding='utf8').encode()).hexdigest(),p.stdout.splitlines()]
    out=HERE/'kernel.json'
    if record:out.write_text(json.dumps({'checked':rows,'wall_seconds':seconds,'version':version},indent=2)+'\n')
    else:assert rows==json.loads(out.read_bytes())['checked']
    print('two independent Lean modules, wall seconds',seconds)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean');ap.add_argument('--cxx');ap.add_argument('--record',action='store_true')
    args=ap.parse_args()
    for f in ('four.py','audit.py','control.py'):
        subprocess.run([sys.executable,'-B',str(HERE/f)],check=True)
    if args.cxx:native(args.cxx,args.record)
    if args.lean:kernel(args.lean,args.record)

