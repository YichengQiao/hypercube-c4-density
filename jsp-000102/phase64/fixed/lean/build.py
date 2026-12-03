"""Cold build of the six integer hull contradictions with Lean 4.19.0."""
import argparse,ctypes,hashlib,json,os,shutil,subprocess,sys,tempfile,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
def run(lean,record):
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0' in version
    with tempfile.TemporaryDirectory(prefix='q8-fixed-hull-') as td:
        d=Path(td);shutil.copyfile(HERE.parents[2]/'phase62/envelope/Farkas62.lean',d/'Farkas62.lean')
        for nm in ('Hull64.lean','PhysicalHull64.lean'):shutil.copyfile(HERE/nm,d/nm)
        for f in (HERE/'data').iterdir():shutil.copyfile(f,d/f.name)
        sig={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(d.iterdir())}
        outputs={};metrics={}
        for name in ['Farkas62','Hull64','PhysicalHull64']+['Case'+s for s in ('35','06','12','14','20','24')]:
            t=time.monotonic()
            if os.name!='nt':
                import resource
                def used():
                    r=resource.getrusage(resource.RUSAGE_CHILDREN);return r.ru_utime+r.ru_stime
                before=used()
            p=subprocess.Popen([lean,'-j1','-DwarningAsError=true','-o',name+'.olean',str(d/(name+'.lean'))],
                cwd=d,env={**os.environ,'LEAN_PATH':str(d)},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            output=p.communicate()[0].decode('utf8',errors='replace').strip()
            if p.returncode:raise RuntimeError(output)
            if os.name=='nt':
                from ctypes import wintypes
                handle=wintypes.HANDLE(int(p._handle))
                cells=[ctypes.c_uint64() for _ in range(4)]
                assert ctypes.windll.kernel32.GetProcessTimes(handle,*(ctypes.byref(x) for x in cells))
                cpu=(cells[2].value+cells[3].value)/1e7
                class Memory(ctypes.Structure):
                    _fields_=[('size',wintypes.DWORD),('faults',wintypes.DWORD)]+[(k,ctypes.c_size_t) for k in ('peak','ws','ppp','pp','pnp','np','page','peakpage')]
                mem=Memory();mem.size=ctypes.sizeof(mem)
                assert ctypes.windll.psapi.GetProcessMemoryInfo(handle,ctypes.byref(mem),mem.size)
                peak=mem.peak//1024
            else:
                cpu=used()-before;peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            outputs[name]=output;metrics[name]=dict(cpu_s=round(cpu,4),wall_s=round(time.monotonic()-t,4),peak_KiB=peak)
            if name.startswith('Case'):assert 'Fixed64Hull.Mask'+name[4:]+'.impossible' in output and 'sorryAx' not in output
            print(name,metrics[name],flush=True)
    val=dict(checked=dict(sources=sig,axioms=outputs),version=version,metrics=metrics)
    dest=HERE/'lean.json'
    if record:dest.write_text(json.dumps(val,indent=1)+'\n',encoding='utf8')
    else:assert json.loads(dest.read_bytes())['checked']==val['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--record',action='store_true')
    x=p.parse_args();run(str(Path(x.lean).resolve()),x.record)


