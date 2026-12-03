"""Seven crossings and no vertical edits. Exact generation by all shore sizes."""
import subprocess as sp,time,resource,hashlib,json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+u.ru_utime+u.ru_stime
def rows():
    return [(46-h,h,15-n,n) if n<=7 else (h,46-h,n,15-n)
            for h in (16,18,20,22)for n in range(4,12)if (15-n)*6>=46-h]
def work(t,store):
    s=cpu()
    for k,f in [('u','axis/upper'),('light','five/light'),('last','five/last')]:
        sp.run(['g++','-std=c++20','-O3','-march=native',str(D.parent/(f+'.cpp')),'-o',str(t/k)],check=True)
    out={}
    def run(k,p,opts,data):
        st=cpu()
        target=t/k
        log=t/(k+'.log')
        if not log.is_file():
            with target.open('wb')as f:
                r=sp.run([str(t/p),*map(str,opts)],input=data,stdout=f,stderr=sp.PIPE,check=True)
            log.write_bytes(r.stderr)
        buf=target.read_bytes()
        out[k]=[buf.count(b'\n'),hashlib.sha256(buf).hexdigest(),log.read_text().strip().split('\n')[-1]]
        print(k,out[k][0],round(cpu()-st,3),flush=True)
        return buf
    def cat(m,a):
        k=f'b{m}_{a}'
        return run(k,'u',[m,3*m-a//2],b'')
    for a,b,m,n in rows():
        k=f'w{m}_{a}'
        if n<=5:
            run(k,'light',[7,m,b,0],cat(m,a))
        else:
            # Do not construct a large catalogue when the denser one is empty.
            if 3*m-a//2 < 3*n-b//2: m,n,a,b=n,m,b,a
            q=cat(m,a)
            if not q:
                run(k,'light',[7,m,b,0],b'')
                continue
            h=cat(n,b)
            if len(q)<len(h):m,n,a,b,q,h=n,m,b,a,h,q
            run(k,'last',[0,n,t/f'b{n}_{b}',7],q)
    report=dict(data=out,cpu_s=cpu()-s,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=D/'geo.json'
    if store:dest.write_text(json.dumps(report,indent=1)+'\n')
    else:assert out==json.loads(dest.read_bytes())['data']
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve()
    t.mkdir(exist_ok=True)
    if any(t.iterdir()):raise ValueError("provide an empty scratch directory")
    work(t,'--record'in sys.argv)
