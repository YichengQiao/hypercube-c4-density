"""Rebuild all proof modules from source in a fresh directory, with optional first-row mode."""
import argparse,hashlib,json,os,shutil,subprocess,sys,tempfile,time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from generate import IDS, BASE, HERE, run as verify_generated

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def call(argv,cwd,env):
    start=time.perf_counter()
    p=subprocess.Popen(list(map(str,argv)),cwd=cwd,env=env,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace')
    out,_=p.communicate()
    if p.returncode or 'sorryAx' in out or "declaration uses 'sorry'" in out:
        raise RuntimeError(f"{argv}\n{out}")
    rec={'wall_s':round(time.perf_counter()-start,3),'output':out.strip()}
    if os.name=='nt':
        import ctypes
        t=[ctypes.c_ulonglong() for _ in range(4)]
        handle=ctypes.c_void_p(int(p._handle))
        if ctypes.windll.kernel32.GetProcessTimes(handle,*(ctypes.byref(v) for v in t)):
            rec['cpu_s']=round((t[2].value+t[3].value)/10**7,3)
        class Memory(ctypes.Structure):
            _fields_=[('cb',ctypes.c_uint32),('PageFaultCount',ctypes.c_uint32)]+[(s,ctypes.c_size_t) for s in
                ['PeakWorkingSetSize','WorkingSetSize','QuotaPeakPagedPoolUsage','QuotaPagedPoolUsage',
                 'QuotaPeakNonPagedPoolUsage','QuotaNonPagedPoolUsage','PagefileUsage','PeakPagefileUsage']]
        mem=Memory();mem.cb=ctypes.sizeof(mem)
        if ctypes.windll.psapi.GetProcessMemoryInfo(handle,ctypes.byref(mem),mem.cb):
            rec['peak_bytes']=mem.PeakWorkingSetSize
    return rec

def main():
    ap=argparse.ArgumentParser()
    default=HERE.parents[2]/'lean4/.toolchain/lean-4.19.0-windows/bin/lean.exe'
    ap.add_argument('--lean',default=os.environ.get('LEAN') or default)
    ap.add_argument('--first',action='store_true');ap.add_argument('--jobs',type=int,choices=(1,2),default=1)
    ap.add_argument('--hyper',action='store_true',help='also check the arbitrary-touch actual-graph theorem')
    ap.add_argument('--receipt',type=Path)
    z=ap.parse_args();exe=shutil.which(str(z.lean)) or str(Path(z.lean).resolve())
    start=time.perf_counter();verify_generated(False)
    rec={'version':call([exe,'--version'],HERE,os.environ.copy()),'modules':{}}
    assert 'version 4.19.0' in rec['version']['output']
    rec['native_independent']=call([sys.executable,'-B',HERE/'independent.py'],HERE,os.environ.copy())
    with tempfile.TemporaryDirectory(prefix='q8-27-covers-') as td:
        tmp=Path(td)
        env=os.environ.copy();env['LEAN_PATH']=td
        def compile_module(name):
            source=BASE/'ledger'/(name+'.lean') if name in ('Physical','Cut','Bridge','Wedge','Density') else HERE/(name+'.lean')
            shutil.copyfile(source,tmp/source.name)
            result=call([exe,'-j1','-DwarningAsError=true','-o',name+'.olean',source.name],tmp,env)
            result['sha256']=sha(source)
            print(name,result['wall_s'],result['output'],flush=True)
            return name,result
        for n in ('Physical','Cut','Bridge','Wedge','Density','Generic','Templates'):
            name,r=compile_module(n);rec['modules'][name]=r
        if z.hyper:
            name,r=compile_module('Hypergraph');rec['modules'][name]=r
        names=['Row371'] if z.first else ['Row'+str(n) for n in IDS]
        with ThreadPoolExecutor(max_workers=z.jobs) as pool:rec['modules'].update(pool.map(compile_module,names))
        if not z.first:
            name,r=compile_module('Collection');rec['modules'][name]=r
    rec['wall_s']=round(time.perf_counter()-start,3)
    rec['sum_module_cpu_s']=round(sum(d.get('cpu_s',0) for d in rec['modules'].values()),3)
    rec['max_single_module_bytes']=max(d.get('peak_bytes',0) for d in rec['modules'].values())
    rec['jobs']=z.jobs
    if z.receipt:z.receipt.write_text(json.dumps(rec,indent=2)+'\n',encoding='utf-8')
    print('Total',rec['wall_s'],rec['sum_module_cpu_s'],rec['max_single_module_bytes'])
if __name__=='__main__':main()

