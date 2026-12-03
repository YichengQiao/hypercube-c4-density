"""Native replay, optionally followed by a fresh physical Lean replay."""
from pathlib import Path
import argparse,gzip,json,hashlib,subprocess,tempfile,sys,time,resource,os
D=Path(__file__).resolve().parent
def clock():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check():
    for f,h in json.loads((D/'sources.json').read_text()).items():
        assert digest(D/f)==h,f
    h=2**64-1;words=[0,0]
    for x,y in json.loads((D/'sharp.json').read_text()):
        d=(y-x).bit_length()-1
        if d==6:h^=1<<x
        else:
            u=x%64
            slot=32*d+u%2**d+(u>>(d+1))*2**d
            words[x//64]|=1<<slot
    src=(D/'Sharp72.lean').read_text()
    for name,num in zip(['sampleHoles','sampleA','sampleB'],[h]+words):
        assert f'def {name} : Nat := {num}\n' in src
    print('locked inputs and sharp physical words agree',flush=True)
def coldlean(exe):
    win=str(exe).endswith('.exe')
    def wp(p):return subprocess.check_output(['wslpath','-w',str(p)],text=True).strip()
    folder=None
    if win:
        temp=subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip()
        folder=subprocess.check_output(['wslpath','-u',temp],text=True).strip()
    with tempfile.TemporaryDirectory(dir=folder)as tmp:
        wd=Path(tmp)/'src'
        subprocess.run([sys.executable,'-B',D/'full.py',wd],check=True)
        cmd=['python.exe','-B',wp(D/'build.py'),wp(wd),'--lean',wp(exe)]if win else[sys.executable,'-B',D/'build.py',wd,'--lean',exe]
        subprocess.run(cmd,check=True)
        if win:return sum(x['cpu_s']for x in json.loads((wd/'built.json').read_text()).values())
    return 0
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path)
    p.add_argument('--stock',action='store_true');p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    t=time.monotonic();s=clock();check()
    for file in ['control.py','project.py','proof.py']:
        argv=[sys.executable,'-B',D/file]
        if file=='proof.py' and a.stock:argv.append('--stock')
        subprocess.run(argv,check=True)
    winsec=coldlean(a.lean.resolve())if a.lean else 0
    out=dict(lean=bool(a.lean),stock=a.stock,cpu_s=clock()-s+winsec,lean_windows_cpu=winsec,
             wall_s=time.monotonic()-t,max_linux_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
             sources_sha=digest(D/'sources.json'))
    if a.receipt:a.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':main()
