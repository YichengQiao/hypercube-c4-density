"""Discover the exact local inputs opened by Python, the C++ compiler and its children."""
from pathlib import Path
import argparse,hashlib,json,os,re,resource,subprocess,sys,tempfile,time
from jobs import CORE,HISTORY,DEEP53

H=Path(__file__).resolve().parent
PROJECT=H.parents[2].resolve()
J=PROJECT/'jsp-000102'

def manifest(paths):
    return {p.relative_to(PROJECT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}

def execution(job):
    label,directory,args=job
    cwd=J/directory
    with tempfile.TemporaryDirectory(prefix='cube59-reads-') as name:
        fn=Path(name)/'trace'
        st=time.monotonic()
        proc=subprocess.run(['strace','-f','-qq','-s','4096','-yy','-e','trace=openat,openat2,execve',
            '-o',str(fn),sys.executable,'-B',*args],cwd=cwd,text=True,stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT)
        if proc.returncode:raise RuntimeError(proc.stdout[-8000:])
        files={cwd/args[0]}
        for l in fn.read_text(errors='replace').splitlines():
            # On a successful open strace prints the absolute pathname in angle brackets.
            m=re.search(r'= (?:[0-9]+)<([^>]+)>',l)
            if not m:continue
            p=Path(m.group(1))
            if not p.is_relative_to(PROJECT) or not p.is_file():continue
            if p.suffix=='.pyc' and p.parent.name=='__pycache__':
                p=p.parent.parent/(p.name.split('.cpython-')[0]+'.py')
            if p.is_file():files.add(p)
        print(label,len(files),'files',round(time.monotonic()-st,2),'wall',flush=True)
        return files

def main():
    p=argparse.ArgumentParser();p.add_argument('group',choices=['core','history','deep']);a=p.parse_args()
    jobs={'core':CORE,'history':HISTORY,'deep':DEEP53}[a.group]
    before=resource.getrusage(resource.RUSAGE_CHILDREN);st=time.monotonic()
    entries={};allfiles=set()
    for j in jobs:
        files=execution(j);allfiles.update(files)
        entries[j[0]]=sorted(p.relative_to(PROJECT).as_posix() for p in files)
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    rec=dict(inputs=manifest(allfiles),by_job=entries,trace_wall=round(time.monotonic()-st,3),
             traced_children_cpu=round(after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,3))
    (H/(a.group+'-files.json')).write_text(json.dumps(rec,indent=1)+'\n')

if __name__=='__main__':main()
