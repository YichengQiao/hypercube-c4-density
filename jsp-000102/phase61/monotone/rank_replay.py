"""Compile a clean copy of the finite seven-vertex-set rank lemma."""
import argparse,hashlib,json,os,shutil,subprocess,tempfile,time
from pathlib import Path
P=Path(__file__).resolve().parent
def run(lean,record):
    src=P/'MonoRank61.lean'
    expected=["'MonoRank61.no_high' depends on axioms: [propext, Quot.sound]",
              "'MonoRank61.bound' depends on axioms: [propext, Classical.choice, Quot.sound]"]
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0' in version
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as t:
        wd=Path(t);shutil.copyfile(src,wd/src.name)
        cp=subprocess.Popen([lean,'-j1','-o','MonoRank61.olean',src.name],cwd=wd,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        msg=cp.communicate()[0].decode().strip().splitlines()
        assert cp.returncode==0 and msg==expected and (wd/'MonoRank61.olean').is_file(),msg
        if os.name=='nt':
            import ctypes as c
            from ctypes import wintypes as w
            b,c0,k,u=(w.FILETIME() for _ in range(4))
            ok=c.windll.kernel32.GetProcessTimes(w.HANDLE(int(cp._handle)),c.byref(b),c.byref(c0),c.byref(k),c.byref(u));assert ok
            tosec=lambda q:((q.dwHighDateTime<<32)+q.dwLowDateTime)/10**7
            cpu=tosec(k)+tosec(u)
            class Counters(c.Structure):
                _fields_=[('cb',w.DWORD),('PageFaultCount',w.DWORD)]+[(n,c.c_size_t) for n in
                    ['PeakWorkingSetSize','WorkingSetSize','QuotaPeakPagedPoolUsage','QuotaPagedPoolUsage',
                    'QuotaPeakNonPagedPoolUsage','QuotaNonPagedPoolUsage','PagefileUsage','PeakPagefileUsage']]
            mem=Counters();mem.cb=c.sizeof(mem)
            assert c.windll.psapi.GetProcessMemoryInfo(w.HANDLE(int(cp._handle)),c.byref(mem),mem.cb)
            peak=mem.PeakWorkingSetSize//1024
        else:
            import resource
            r=resource.getrusage(resource.RUSAGE_CHILDREN);cpu=r.ru_utime+r.ru_stime;peak=r.ru_maxrss
    facts=dict(source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),stdout=expected)
    cost=dict(cpu=round(cpu,3),wall=round(time.monotonic()-start,3),peak_KiB=peak)
    if record:(P/'rank-replay.json').write_text(json.dumps(dict(checked=facts,version=version,cost=cost),indent=1)+'\n')
    else:assert json.loads((P/'rank-replay.json').read_bytes())['checked']==facts
    print(version);print('\n'.join(msg));print(cost)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--record',action='store_true')
    a=p.parse_args();run(str(Path(a.lean).resolve()) if Path(a.lean).exists() else a.lean,a.record)
