"""Uncapped unless --limited is requested. Any capped row remains open."""
from align import *
import random
def build(work,cpuonly,inc,limited):
    src=(D/'alternate.cpp').read_text()
    if limited:
        src=src.replace('if(a.n+b.n>43)break;', 'if(a.n+b.n>43||r[2])break; if(r[0]>=5000){r[2]=2;break;}')
        assert 'r[2]=2' in src
    cmd=['g++','-std=c++20','-O3','-march=native','-I'+str(J/'phase72/bulk'),'-x','c++','-','-o',work/'scan']
    if not cpuonly:cmd+=['-DGPU','-I'+inc,'-L/usr/lib/wsl/lib','-lcuda']
    subprocess.run(cmd,input=src.encode(),check=True)
    with (work/'bank').open('w')as f:
        for row in read(J/'phase64/census/atlas132.json.gz')['graphs']:print(*row[:7],file=f)
def run(o):
    t=cpu();w=time.monotonic()
    work=o.work;work.mkdir(exist_ok=True)
    if o.build:build(work,not o.ptx,o.include,o.limited)
    assert stamp(o.feed)==read(D/'fit12.json')['checked']['cores']
    ls=o.feed.read_bytes().splitlines(True)
    if o.sample:
        idx=sorted(random.Random(7466).sample(range(len(ls)),o.sample))
    else:idx=list(range(o.start,min(len(ls),o.end)))
    dat=b''.join(ls[i] for i in idx)
    res=subprocess.run([work/'scan',work/'bank',str(o.batch),o.ptx or 'cpu'],input=dat,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=o.timeout)
    if res.returncode:print(res.stderr[-3000:]);res.check_returncode()
    rows=[list(map(int,z.split()))for z in res.stdout.splitlines()]
    assert all(i==a[0]for i,a in enumerate(rows)) and len(rows)==len(idx)
    misses=[idx[i]for i,_,_,x in rows if x]
    ck=dict(input=sha(dat),rows=len(rows),miss=misses)
    out=dict(checked=ck,sha=sha(res.stdout),totals=list(map(sum,zip(*rows)))[1:],ptx=stamp(o.ptx)if o.ptx else None,
             backend=res.stderr.decode().strip(),cpu_s=cpu()-t,wall_s=time.monotonic()-w,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if not o.limited:
        ck['output']=sha(res.stdout)
    tag='far'if o.limited else 'uncapped'
    lock=D/(f'{tag}{o.sample}-{o.start}-{idx[-1]}.json.gz')
    if o.record:lock.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
    if lock.exists():assert read(lock)['checked']==ck
    print(len(misses),{i:k for i,k in out.items()if i!='checked'})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('feed',type=Path)
    p.add_argument('--ptx',type=Path)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    for name,n in [('batch',112),('start',0),('end',999999),('sample',0),('timeout',120)]:
        p.add_argument('--'+name,type=int,default=n)
    p.add_argument('--build',action='store_true');p.add_argument('--record',action='store_true')
    p.add_argument('--limited',action='store_true')
    run(p.parse_args())
