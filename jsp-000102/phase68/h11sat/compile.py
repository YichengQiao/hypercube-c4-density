"""Portable sequential Lean process meter. All generated files are in the staging directory."""
import ctypes,json,os,subprocess,sys,time
from pathlib import Path
def run(lean,wd,modules):
    wd=Path(wd);stats={}
    for name in modules:
        start=time.monotonic()
        if os.name!='nt':
            import resource
            a=resource.getrusage(resource.RUSAGE_CHILDREN)
        p=subprocess.Popen([lean,'-j1','-DwarningAsError=true','-o',name+'.olean',str(wd/(name+'.lean'))],
            cwd=wd,env={**os.environ,'LEAN_PATH':str(wd)},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=p.communicate()[0].decode().strip()
        if p.returncode or 'sorryAx' in out:raise RuntimeError(name+'\n'+out)
        if os.name=='nt':
            from ctypes import wintypes
            h=wintypes.HANDLE(int(p._handle));tt=[ctypes.c_uint64() for _ in range(4)]
            assert ctypes.windll.kernel32.GetProcessTimes(h,*(ctypes.byref(z) for z in tt))
            cpu=(tt[2].value+tt[3].value)/1e7
            class Mem(ctypes.Structure):
                _fields_=[('size',wintypes.DWORD),('faults',wintypes.DWORD)]+[(k,ctypes.c_size_t) for k in ('peak','ws','ppp','pp','pnp','np','page','peakpage')]
            mem=Mem();mem.size=ctypes.sizeof(mem);assert ctypes.windll.psapi.GetProcessMemoryInfo(h,ctypes.byref(mem),mem.size)
            rss=mem.peak//1024
        else:
            b=resource.getrusage(resource.RUSAGE_CHILDREN);cpu=b.ru_utime+b.ru_stime-a.ru_utime-a.ru_stime;rss=b.ru_maxrss
        stats[name]=dict(cpu_s=round(cpu,4),wall_s=round(time.monotonic()-start,4),peak_KiB=rss,output=out)
    return stats
if __name__=='__main__':print(json.dumps(run(sys.argv[1],sys.argv[2],sys.argv[3:])))
