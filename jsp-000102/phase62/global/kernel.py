"""Clean replay of the three standard-library Lean modules, with kernel axiom checks."""
from pathlib import Path
import argparse, ctypes, hashlib, json, os, shutil, subprocess, tempfile, time
HERE=Path(__file__).resolve().parent

def compile_one(exe,name,d,env):
    st=time.perf_counter()
    if os.name!='nt':
        import resource
        before=resource.getrusage(resource.RUSAGE_CHILDREN)
    shutil.copyfile(HERE/(name+'.lean'),d/(name+'.lean'))
    p=subprocess.Popen([str(exe),'-DwarningAsError=true','-j','1','-o',str(d/(name+'.olean')),name+'.lean'],
                env=env,cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    msg=p.communicate()[0]
    used=time.perf_counter()-st
    if p.returncode:raise RuntimeError(msg)
    for row in msg.splitlines():
        assert 'depends on axioms:' in row and not any(t in row for t in ['sorryAx','ofReduceBool','Lean.trustCompiler']),row
    final=name+('.atMostOneLeaf' if name=='Leaf62' else '.atMostThree')
    assert final in msg
    if os.name=='nt':
        from ctypes import wintypes as w
        a,b,k,u=(ctypes.c_uint64() for i in range(4))
        if not ctypes.windll.kernel32.GetProcessTimes(w.HANDLE(int(p._handle)),*[ctypes.byref(x) for x in (a,b,k,u)]):raise OSError()
        cpu=(k.value+u.value)/1e7;rss=None
    else:
        after=resource.getrusage(resource.RUSAGE_CHILDREN);cpu=after.ru_stime+after.ru_utime-before.ru_stime-before.ru_utime;rss=after.ru_maxrss
    return dict(module=name,source_sha256=hashlib.sha256((HERE/(name+'.lean')).read_bytes()).hexdigest(),
                axioms=msg.splitlines(),cpu_seconds=round(cpu,3),wall_seconds=round(used,3),max_rss_KiB=rss)

def run(exe):
    exe=Path(exe).resolve();version=subprocess.check_output([exe,'--version'],text=True).strip()
    assert 'version 4.19.0' in version
    with tempfile.TemporaryDirectory(prefix='q8-full62-') as tmp:
        d=Path(tmp);env=dict(os.environ,LEAN_PATH=str(d))
        rows=[compile_one(exe,n,d,env) for n in ['Full62','Lift62','Leaf62']]
    return dict(lean=version,rows=rows)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',default=shutil.which('lean'));p.add_argument('--record',action='store_true')
    a=p.parse_args();tri=run(a.lean);path=HERE/'kernel.json'
    if a.record:path.write_text(json.dumps(tri,indent=1)+'\n')
    else:
        old=json.loads(path.read_bytes())['rows']
        assert [[r[k] for k in ['module','source_sha256','axioms']] for r in old]==[[r[k] for k in ['module','source_sha256','axioms']] for r in tri['rows']]
    print([(r['module'],r['cpu_seconds'],r['wall_seconds']) for r in tri['rows']])
