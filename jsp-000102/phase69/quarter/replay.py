"""Rebuild the list if requested and compile the standalone module in an empty directory."""
import argparse,hashlib,json,os,shutil,subprocess,tempfile,time
from pathlib import Path
from graphs import D,run

def compile_check(lean):
    start=time.perf_counter()
    log=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0' in log
    files=('graphs.edges','Quarter69.lean')
    with tempfile.TemporaryDirectory() as td:
        place=Path(td)
        for f in files:shutil.copyfile(D/f,place/f)
        env=dict(os.environ);env.pop('LEAN_PATH',None)
        if os.name!='nt':
            import resource
            before=resource.getrusage(resource.RUSAGE_CHILDREN)
        child=subprocess.Popen([lean,'-j','1','-DwarningAsError=true',str(place/files[1])],
                               cwd=place,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        text,_=child.communicate()
        assert child.returncode==0,text
        if os.name=='nt':
            import ctypes
            fields=[ctypes.c_uint64() for i in range(4)]
            ok=ctypes.windll.kernel32.GetProcessTimes(ctypes.c_void_p(int(child._handle)),
                                                      *(ctypes.byref(x) for x in fields))
            assert ok
            cost=(fields[2].value+fields[3].value)/1e7
        else:
            after=resource.getrusage(resource.RUSAGE_CHILDREN)
            cost=(after.ru_utime+after.ru_stime)-(before.ru_utime+before.ru_stime)
    lines=text.strip().splitlines()
    assert len(lines)==6 and not any('sorry' in line for line in lines)
    data=dict(axioms=lines,sha256={f:hashlib.sha256((D/f).read_bytes()).hexdigest() for f in files})
    return dict(checked=data,lean=log,cpu_s=round(cost,3),wall_s=round(time.perf_counter()-start,3))

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--lean',default='lean')
    a.add_argument('--lean-only',action='store_true')
    a.add_argument('--record',action='store_true')
    args=a.parse_args()
    if not args.lean_only:run()
    lean=shutil.which(args.lean) or str(Path(args.lean).resolve())
    result=compile_check(lean)
    dest=D/'lean.json'
    if args.record:dest.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result['checked']==json.loads(dest.read_bytes())['checked']
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
