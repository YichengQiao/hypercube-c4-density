"""Compile the physical dense-face dichotomy in a clean Lean 4.19.0 search path."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
MODULES=['Dense59','Triangle59','DenseTriangle59','TournamentSlots59','Tournament59','Global59','Unique59']
FINAL="'Unique59.physicalDichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]"

def measurements(p,elapsed):
    record={'wall_seconds':round(elapsed,4)}
    if os.name=='nt':
        from ctypes import wintypes
        handle=wintypes.HANDLE(int(p._handle));t=[ctypes.c_uint64() for _ in range(4)]
        assert ctypes.windll.kernel32.GetProcessTimes(handle,*(ctypes.byref(x) for x in t))
        class Memory(ctypes.Structure):
            _fields_=[('size',wintypes.DWORD),('faults',wintypes.DWORD)]+[(k,ctypes.c_size_t)
                for k in ('peakWS','WS','peakPaged','paged','peakNonPaged','nonPaged','page','peakPage')]
        mem=Memory();mem.size=ctypes.sizeof(mem)
        assert ctypes.windll.psapi.GetProcessMemoryInfo(handle,ctypes.byref(mem),mem.size)
        record.update(cpu_seconds=round((t[2].value+t[3].value)*1e-7,4),peak_rss_bytes=mem.peakWS)
    return record

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',default='lean');ap.add_argument('--record',action='store_true')
    a=ap.parse_args()
    version=subprocess.check_output([a.lean,'--version'],text=True).strip()
    if 'version 4.19.0' not in version:raise ValueError(version)
    inputs={n:hashlib.sha256((HERE/(n+'.lean')).read_bytes()).hexdigest() for n in MODULES}
    path=HERE/'lean-cold.json'
    if not a.record:assert json.loads(path.read_bytes())['sha256']==inputs
    record={};reports={}
    with tempfile.TemporaryDirectory(prefix='dense-faces-59-') as tmp:
        env={**os.environ,'LEAN_PATH':tmp}
        for n in MODULES:
            start=time.monotonic()
            p=subprocess.Popen([a.lean,'-j1','-DwarningAsError=true','-o',str(Path(tmp)/(n+'.olean')),n+'.lean'],
                  cwd=HERE,env=env,text=True,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            out=p.communicate()[0].strip()
            if p.returncode or 'sorryAx' in out or 'ofReduceBool' in out:raise SystemExit(out)
            record[n]=measurements(p,time.monotonic()-start);reports[n]=out
    assert FINAL in reports['Unique59']
    data=dict(sha256=inputs,modules=record,axioms=reports,lean=version,wall_seconds=round(sum(x['wall_seconds'] for x in record.values()),4))
    if os.name=='nt':data.update(cpu_seconds=round(sum(x['cpu_seconds'] for x in record.values()),4),
                                 peak_rss_bytes=max(x['peak_rss_bytes'] for x in record.values()))
    if a.record:path.write_text(json.dumps(data,indent=2)+'\n')
    else:assert json.loads(path.read_bytes())['axioms']==reports
    print(FINAL, {k:v for k,v in data.items() if k in ('wall_seconds','cpu_seconds','peak_rss_bytes')})
if __name__=='__main__':main()
