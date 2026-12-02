"""Recreate the physical LRAT result and then compile the actual four-chart Q8 transport."""
import argparse,ctypes,hashlib,json,os,shutil,subprocess,sys,tempfile,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
LOCAL=HERE.parent/'localproof'
PREV=HERE.parents[1]/'phase62/global'
OLD=HERE.parents[1]/'phase61/shore'
DEP=[(PREV,'Full62'),(HERE,'Transfer63'),(HERE,'Exceptional63')]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    files=[root/(name+'.lean') for root,name in DEP]+[LOCAL/f for f in
        ('LocalCaps63.lean','MaskBridge63.lean','bridge107.py','encoder107.py','labels107.py','refute107.py','mask107.drat.gz')]+[
        OLD/'ProofRow.lean',OLD/'compact.py',HERE.parent/'shore/run.py',HERE/'dense107.json']
    return {p.relative_to(HERE.parents[1]).as_posix():sha(p) for p in files}
def compile_files(lean,data):
    with tempfile.TemporaryDirectory(prefix='Q8-exceptional63-lean-') as tmp:
        work=Path(tmp)
        for name in ('Mask107','MaskBridge63','LocalCaps63'):
            shutil.copyfile(data/(name+'.olean'),work/(name+'.olean'))
        rows={}
        for d,name in DEP:
            f=d/(name+'.lean');shutil.copyfile(f,work/f.name)
            env=dict(os.environ,LEAN_PATH=str(work));st=time.monotonic()
            if os.name!='nt':
                import resource
                old=resource.getrusage(resource.RUSAGE_CHILDREN)
            proc=subprocess.Popen([lean,'-j1','-DwarningAsError=true','-o',name+'.olean',f.name],cwd=work,env=env,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            out=proc.communicate()[0].strip();dt=time.monotonic()-st
            if proc.returncode:raise RuntimeError(out)
            if os.name=='nt':
                from ctypes import wintypes
                times=[ctypes.c_uint64() for i in range(4)]
                assert ctypes.windll.kernel32.GetProcessTimes(wintypes.HANDLE(int(proc._handle)),*(ctypes.byref(t) for t in times))
                used=sum(t.value for t in times[2:])/1e7;rss=None
            else:
                new=resource.getrusage(resource.RUSAGE_CHILDREN);used=new.ru_stime+new.ru_utime-old.ru_stime-old.ru_utime;rss=new.ru_maxrss
            assert 'sorryAx' not in out and 'depends on axioms:' in out
            rows[name]=dict(output=out,cpu=round(used,3),wall=round(dt,3),max_rss_kib=rss)
        assert "'Exceptional63.excludes' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]" in rows['Exceptional63']['output']
        return rows
def run(lean):
    import resource
    lean=str(Path(lean).resolve());start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='Q8-exceptional63-cold-') as tmp:
        d=Path(tmp);subprocess.run([sys.executable,'-B',LOCAL/'bridge107.py','--lean',lean,'--export',d],check=True)
        split=time.monotonic()
        if lean.lower().endswith('.exe'):
            win=lambda p:subprocess.check_output(['wslpath','-w',str(p)],text=True).strip()
            rows=json.loads(subprocess.check_output(['python.exe','-B',win(Path(__file__).resolve()),'--lean',win(lean),
                    '--compile',win(d)],text=True))
        else:rows=compile_files(lean,d)
        upstream={n:sha(d/n) for n in ('Mask107.lean','vars.txt','rules.txt','full.txt','core.txt','core.ids','dense.lrat')}
    ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    return dict(checked=dict(source_sha256=sources(),exported_sha256=upstream,axioms={n:r['output'] for n,r in rows.items()}),
        cost=dict(new_compilations=rows,wall_s=round(time.monotonic()-start,3),upstream_wall_s=round(split-start,3),
            total_linux_child_cpu=round(ch.ru_utime+ch.ru_stime,3),linux_child_max_rss_kib=ch.ru_maxrss,
            separate_windows_lean_cpu=lean.lower().endswith('.exe')))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--compile',type=Path);p.add_argument('--record',action='store_true')
    a=p.parse_args()
    if a.compile:print(json.dumps(compile_files(a.lean,a.compile)));sys.exit()
    v=run(a.lean);f=HERE/'exceptional-kernel.json'
    if a.record:f.write_text(json.dumps(v,indent=1)+'\n')
    else:assert v['checked']==json.loads(f.read_bytes())['checked']
    print(v['cost']['wall_s'],v['cost']['upstream_wall_s'],[(k,r['cpu']) for k,r in v['cost']['new_compilations'].items()])
