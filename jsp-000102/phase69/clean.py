"""Hash-lock and compile all archived Lean modules in a new directory.
Run: python -B clean.py --lean /path/to/lean [--receipt /path/to/result.json]
"""
import argparse, ctypes, hashlib, json, os, re, shutil, subprocess, tempfile, time
from pathlib import Path

D=Path(__file__).resolve().parent
J=D.parent
LOCK=D/'lean-sources.json'

def inputs():
    lock=json.loads(LOCK.read_bytes())
    files={}
    for rel,sha in lock.items():
        path=J/rel
        if path.name in files:raise ValueError('duplicate build basename: '+rel)
        b=path.read_bytes()
        if hashlib.sha256(b).hexdigest()!=sha:raise ValueError('source hash mismatch: '+rel)
        files[path.name]=(path,b)
    return files

def order(files):
    # All non-Std imports must come from the same pinned, flat source set.
    deps={};inc={}
    for k,(path,data) in files.items():
        if path.suffix!='.lean':continue
        text=data.decode('utf-8');mod=path.stem
        deps[mod]=[n for n in re.findall(r'^import\s+(\w+)\s*$',text,re.MULTILINE) if n!='Std']
        inc[mod]=re.findall(r'include_str\s+"([^"]+)"',text)
        for extra in inc[mod]:
            if files[extra][0]!=path.parent/extra:raise ValueError('mismatched include_str: '+k+'/'+extra)
    out=[]
    while len(out)<len(deps):
        for n,need in deps.items():
            if n not in out and set(need).issubset(out):
                out.append(n);break
        else:raise ValueError('missing import or cycle: '+str(set(deps)-set(out)))
    return out,deps,inc

def build(lean,root,name):
    if os.name!='nt':
        import resource
        before=resource.getrusage(resource.RUSAGE_CHILDREN)
    start=time.monotonic()
    p=subprocess.Popen([lean,'-j1','-DwarningAsError=true','-o',name+'.olean',str(root/(name+'.lean'))],
                        cwd=root,env={**os.environ,'LEAN_PATH':str(root)},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
    stdout=p.communicate()[0]
    if p.returncode!=0 or 'sorryAx' in stdout or not (root/(name+'.olean')).is_file():
        raise RuntimeError(name+'\n'+stdout)
    elapsed=time.monotonic()-start
    extra={}
    if os.name=='nt':
        from ctypes import wintypes
        z=[ctypes.c_uint64() for _ in range(4)]
        assert ctypes.windll.kernel32.GetProcessTimes(wintypes.HANDLE(int(p._handle)),*[ctypes.byref(x) for x in z])
        cpu=(z[2].value+z[3].value)/1e7
        if ctypes.sizeof(ctypes.c_void_p)==8:
            # 64-bit PROCESS_MEMORY_COUNTERS starts with two DWORDs then SIZE_T PeakWorkingSetSize.
            counters=(ctypes.c_uint64*10)()
            if ctypes.windll.kernel32.K32GetProcessMemoryInfo(wintypes.HANDLE(int(p._handle)),ctypes.byref(counters),ctypes.sizeof(counters)):
                extra['peak_kib']=counters[1]//1024
    else:
        after=resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu=after.ru_utime-before.ru_utime+after.ru_stime-before.ru_stime
        extra['cumulative_peak_child_kib']=after.ru_maxrss
    return dict(cpu_s=round(cpu,3),wall_s=round(elapsed,3),exit_code=p.returncode,axioms=stdout.strip().splitlines(),**extra)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean');parser.add_argument('--receipt',type=Path)
    args=parser.parse_args();lean=shutil.which(args.lean)
    if not lean:parser.error('Lean 4.19.0 executable required')
    lean=str(Path(lean).resolve())
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0,' in version and '6caaee842e94' in version,version
    files=inputs();mods,depends,include=order(files)
    rows=[]
    with tempfile.TemporaryDirectory(prefix='eight-cube-69-') as tmp:
        root=Path(tmp)
        for k,(_,data) in files.items():(root/k).write_bytes(data)
        for name in mods:
            p,data=files[name+'.lean']
            row=dict(module=name,source=p.relative_to(J).as_posix(),sha256=hashlib.sha256(data).hexdigest(),
                imports=depends[name],includes=include[name],**build(lean,root,name))
            rows.append(row);print(name,row['cpu_s'],'CPU s',flush=True)
    receipt=dict(version=version,lock_sha256=hashlib.sha256(LOCK.read_bytes()).hexdigest(),modules=rows,
                 cpu_s=round(sum(r['cpu_s'] for r in rows),3),wall_s=round(sum(r['wall_s'] for r in rows),3))
    if args.receipt:args.receipt.write_text(json.dumps(receipt,indent=1)+'\n',encoding='utf-8')
    print(len(mods),'modules,',receipt['cpu_s'],'CPU s,',receipt['wall_s'],'wall s')
if __name__=='__main__':main()

