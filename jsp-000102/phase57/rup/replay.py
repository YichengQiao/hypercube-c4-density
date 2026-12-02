"""Replay the complete compiled stdlib LRAT check and independent kernel RUP samples."""
import argparse,hashlib,json,os,shutil,subprocess,sys,tempfile,time
from pathlib import Path
from extract import H,generate
from samples import examples

def call(command,where,env):
    start=time.perf_counter()
    proc=subprocess.Popen(list(map(str,command)),cwd=where,env=env,text=True,encoding='utf-8',
                          errors='replace',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out,_=proc.communicate()
    if proc.returncode or "sorryAx" in out or "declaration uses 'sorry'" in out:raise RuntimeError(out)
    rec={'wall_seconds':round(time.perf_counter()-start,4),'output':out.strip()}
    if os.name=='nt':
        import ctypes
        tt=[ctypes.c_ulonglong() for _ in range(4)];handle=ctypes.c_void_p(int(proc._handle))
        if ctypes.windll.kernel32.GetProcessTimes(handle,*(ctypes.byref(v) for v in tt)):
            rec['cpu_seconds']=round((tt[2].value+tt[3].value)/1e7,4)
        class Mem(ctypes.Structure):
            _fields_=[('cb',ctypes.c_uint32),('faults',ctypes.c_uint32)]+[(n,ctypes.c_size_t) for n in
                      ('peak','ws','qPeak','q','npPeak','np','page','pPeak')]
        mm=Mem();mm.cb=ctypes.sizeof(mm)
        if ctypes.windll.psapi.GetProcessMemoryInfo(handle,ctypes.byref(mm),mm.cb):
            rec['peak_bytes']=mm.peak
    return rec

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',type=Path,default=os.environ.get('LEAN') or H.parents[2]/'lean4/.toolchain/lean-4.19.0-windows/bin/lean.exe')
    p.add_argument('--samples',action='store_true',help='include 14 original ordered-RUP sample steps by kernel reduction')
    p.add_argument('--receipt',type=Path)
    args=p.parse_args();exe=shutil.which(str(args.lean)) or str(args.lean.resolve())
    start=time.perf_counter()
    with tempfile.TemporaryDirectory(prefix='q8-lrat401-') as directory:
        t=Path(directory);env=os.environ.copy();env['LEAN_PATH']=str(t)
        data={'version':subprocess.check_output([exe,'--version'],text=True).strip(),'instance':generate(t),'modules':{}}
        assert 'version 4.19.0' in data['version']
        mods=['RUP401','KernelRUP']
        if args.samples:data['sample_rows']=examples(t);mods.append('TraceSamples')
        for m in mods:
            if m!='TraceSamples':shutil.copyfile(H/(m+'.lean'),t/(m+'.lean'))
            source=t/(m+'.lean');r=call([exe,'-j1','-DwarningAsError=true','-o',m+'.olean',source],t,env)
            r['sha256']=hashlib.sha256(source.read_bytes()).hexdigest()
            data['modules'][m]=r
            print(m,r['wall_seconds'],r['output'],flush=True)
        data['total_wall_seconds']=round(time.perf_counter()-start,4)
    if args.receipt:args.receipt.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print(data['total_wall_seconds'])
if __name__=='__main__':main()

