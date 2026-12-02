"""Cold-check the four independent physical orbit choices, their exact size, and the local cap."""
import argparse,ctypes,hashlib,json,os,shutil,subprocess,sys,tempfile,time
from pathlib import Path
import exceptional_lean as base
HERE=Path(__file__).resolve().parent
EXTRA=('Orbit63','FourOrbits63','OrbitSize63')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def compile_in(lean,upstream):
    with tempfile.TemporaryDirectory(prefix='Q8-orbit63-lean-') as temp:
        d=Path(temp)
        for n in ('LocalCaps63','Mask107','MaskBridge63'):
            shutil.copyfile(upstream/(n+'.olean'),d/(n+'.olean'))
        shutil.copyfile(HERE/'orbit960.txt',d/'orbit960.txt')
        result={}
        for root,n in base.DEP+[(HERE,k) for k in EXTRA]:
            name=n+'.lean'
            shutil.copyfile(root/name,d/name)
            st=time.monotonic()
            if os.name!='nt':
                import resource
                then=resource.getrusage(resource.RUSAGE_CHILDREN)
            q=subprocess.Popen([lean,'-j1','-DwarningAsError=true','-o',n+'.olean',str((d/name).resolve())],cwd=d,
                    env=dict(os.environ,LEAN_PATH=str(d)),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            out=q.communicate()[0].strip()
            if q.returncode:raise RuntimeError(out)
            if os.name=='nt':
                from ctypes import wintypes
                u=[ctypes.c_uint64() for i in range(4)]
                assert ctypes.windll.kernel32.GetProcessTimes(wintypes.HANDLE(int(q._handle)),*(ctypes.byref(t) for t in u))
                secs=sum(v.value for v in u[2:])/1e7
            else:
                now=resource.getrusage(resource.RUSAGE_CHILDREN)
                secs=now.ru_utime+now.ru_stime-then.ru_utime-then.ru_stime
            assert 'depends on axioms' in out and 'sorryAx' not in out
            result[n]=dict(output=out,cpu_s=round(secs,3),wall_s=round(time.monotonic()-st,3))
        return result
def run(lean):
    import resource
    lean=str(Path(lean).resolve());st=time.monotonic()
    subprocess.run([sys.executable,'-B',HERE/'orbit_table.py'],check=True)
    with tempfile.TemporaryDirectory(prefix='Q8-orbit63-upstream-') as tmp:
        tmp=Path(tmp)
        subprocess.run([sys.executable,'-B',base.LOCAL/'bridge107.py','--lean',lean,'--export',tmp],check=True)
        if lean.lower().endswith('.exe'):
            win=lambda p:subprocess.check_output(['wslpath','-w',str(p)],text=True).strip()
            rows=json.loads(subprocess.check_output(['python.exe','-B',win(Path(__file__).resolve()),'--lean',win(lean),'--compile',win(tmp)],text=True))
        else:rows=compile_in(lean,tmp)
    rates=resource.getrusage(resource.RUSAGE_CHILDREN)
    checked=dict(canonical_sources=base.sources(),orbit_sources={f:sha(HERE/f) for f in
            ['Orbit63.lean','FourOrbits63.lean','OrbitSize63.lean','orbit_table.py','orbit960.txt']},
            axioms={k:v['output'] for k,v in rows.items()})
    return dict(checked=checked,cost=dict(wall_s=round(time.monotonic()-st,3),compiled=rows,
        linux_child_cpu_s=round(rates.ru_stime+rates.ru_utime,3),linux_peak_rss_kib=rates.ru_maxrss,
        compilation_cpu_separate_on_windows=lean.lower().endswith('.exe')))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--lean',required=True);a.add_argument('--compile',type=Path);a.add_argument('--record',action='store_true')
    arg=a.parse_args()
    if arg.compile:print(json.dumps(compile_in(arg.lean,arg.compile)));sys.exit()
    info=run(arg.lean);file=HERE/'orbit-kernel.json'
    if arg.record:file.write_text(json.dumps(info,indent=1)+'\n')
    else:assert json.loads(file.read_bytes())['checked']==info['checked']
    print('elapsed',info['cost']['wall_s'],'lean CPU',sum(x['cpu_s'] for x in info['cost']['compiled'].values()))
