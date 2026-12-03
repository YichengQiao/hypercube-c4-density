"""Compile the regenerated certificates and the physical-period theorem in one empty module tree."""
from pathlib import Path
import json,os,shutil,subprocess as sp,sys,tempfile,time

def compile_all(src,lean):
    with tempfile.TemporaryDirectory(prefix='facet64-aggregate-') as tmp:
        wd=Path(tmp)/'lean';shutil.copytree(src,wd)
        names=[f'Case{i:02}' for i in range(39)]+['Dense64','Aperiodic64']
        measured=[]
        for name in names:
            t=os.times();start=time.monotonic()
            p=sp.Popen([lean,'-j1','-DwarningAsError=true','-o',str(wd/(name+'.olean')),str(wd/(name+'.lean'))],cwd=wd,
                       env={**os.environ,'LEAN_PATH':str(wd)},stdout=sp.PIPE,stderr=sp.STDOUT)
            msg=p.communicate()[0].decode('utf-8').strip()
            if p.returncode:raise RuntimeError(name+'\n'+msg)
            if os.name=='nt':
                import ctypes
                from ctypes import wintypes
                h=wintypes.HANDLE(int(p._handle));ts=[ctypes.c_uint64() for _ in range(4)]
                assert ctypes.windll.kernel32.GetProcessTimes(h,*(ctypes.byref(x) for x in ts))
                sec=(ts[2].value+ts[3].value)/1e7
                class Memory(ctypes.Structure):
                    _fields_=[('size',wintypes.DWORD),('faults',wintypes.DWORD)]+[(k,ctypes.c_size_t)
                        for k in ('peak','ws','ppp','pp','pnp','np','page','peakpage')]
                m=Memory();m.size=ctypes.sizeof(m)
                assert ctypes.windll.psapi.GetProcessMemoryInfo(h,ctypes.byref(m),m.size)
                peak=m.peak//1024
            else:
                import resource
                tt=os.times();sec=tt.children_user+tt.children_system-t.children_user-t.children_system
                peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            measured.append(dict(name=name,cpu_s=round(sec,4),wall_s=round(time.monotonic()-start,4),peak_KiB=peak,axioms=msg))
        print(json.dumps(measured))
if __name__=='__main__':compile_all(sys.argv[1],sys.argv[2])
