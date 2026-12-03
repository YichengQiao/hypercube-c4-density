"""The z=1 min-seven geometry, including all possible horizontal splits."""
import sys,tempfile,time,resource,hashlib,json,gzip,subprocess
from pathlib import Path
P=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+u.ru_utime+u.ru_stime
def cc(src,exe):
    subprocess.run(['g++','-std=c++20','-O3','-march=native',src,'-o',exe],check=True)
def run(cmd,data=b''):
    def cap():
        resource.setrlimit(resource.RLIMIT_AS,(1_920_000_000,1_920_000_000))
    return subprocess.run([str(arg)for arg in cmd],input=data,capture_output=True,
                           preexec_fn=cap,check=True,timeout=70)
def sweep(d):
    start=cpu()
    cc(P.parent/'axis/upper.cpp',d/'u')
    cc(P/'light.cpp',d/'lt')
    sheets={};cache={};shapes=set();rows=[]
    def layer(x,a):
        if (x,a) not in cache:
            assert a<=6*x
            data=run([d/'u',x,3*x-a//2]).stdout
            sheets[f'{x}-{a}']=[len(data.splitlines()),sha(data)]
            cache[x,a]=data
        return cache[x,a]
    for a in range(0,23,2):
        b=46-a
        for x in range(5,10):
            y=14-x
            if a>6*x or b>6*y:continue
            L=layer(x,a)
            if not L:
                rows.append([a,x,None]);continue
            assert a>=16
            m,n,c,h=(x,y,a,b) if x>=y else (y,x,b,a)
            src=layer(m,c)
            ret=run([d/'lt',7,m,h,1],src)
            stat=list(map(int,ret.stderr.split()[-4:]))
            assert len(ret.stdout.splitlines())==stat[-1]
            rows.append([a,x,stat,sha(ret.stdout)])
            shapes.update(s.strip()for s in ret.stdout.splitlines())
            print(a,x,stat,len(shapes),cpu()-start,flush=True)
    data=b''.join(s+b'\n'for s in sorted(shapes))
    (d/'all').write_bytes(data)
    q=dict(sheets=sheets,rows=rows,n=len(shapes),sha256=sha(data))
    return dict(checked=q,cpu=cpu()-start,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    d=Path(sys.argv[1]).resolve()
    d.mkdir(parents=True,exist_ok=True)
    q=sweep(d);f=P/'geometry.json'
    if '--record' in sys.argv:f.write_text(json.dumps(q,indent=2)+'\n')
    assert q['checked']==json.loads(f.read_bytes())['checked']
    print(q['checked']['n'],q['cpu'],q['peak_kib'])

