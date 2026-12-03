"""Sparse precomputed far pairs and a single GPU pass. Native C++ CPU alternative."""
from build import *
def source():
    return (R/'odd58/check.cu').read_text().split('extern "C"')[0]+(D/'tail.h').read_text()
def compile(o):
    for label,k in [('partners','part'),('play','play')]:
        cmd=['g++','-std=c++20','-O3','-march=native',D/(label+'.cpp'),'-o',o.work/k]
        if o.ptx and label=='play':cmd+=['-DFAR_GPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
        subprocess.run(cmd,check=True)
def bank(d):
    rows=json.load(gzip.open(R.parent/'phase64/census/atlas132.json.gz'))['graphs']
    assert len(rows)==122 and sum(z[6]for z in rows)==3375360
    with (d/'bank').open('w')as f:
        for row in rows:print(*row[:7],file=f)
def make(o,k):
    d=o.work;t=cpu();w=time.monotonic();name=f'b{k}'
    q=(d/'inputs').read_bytes().splitlines()[-9:][k]
    with (d/name).open('wb')as out:
        r=subprocess.run([d/'part',d/'bank'],input=q+b'\n',stdout=out,stderr=subprocess.PIPE,check=True)
    ck=dict(input=stamp(d/'bank'),output=stamp(d/name),stats=list(map(int,r.stderr.split())))
    lock(d,name,ck,t,w,o.record)
def replay(o,k):
    d=o.work;t=cpu();w=time.monotonic();name=f'b{k}';b=d/name
    basis=json.loads((D/(name+'.json')).read_text())['checked']
    assert stamp(b)==basis['output']
    tag=f'v{k}-215';x=d/(tag+'.txt')
    near=json.loads((D/(tag+'.json')).read_text())['checked'];assert stamp(x)==near['output']
    cmd=[d/'play',b,o.ptx or '-',str(o.batch)]
    with x.open('rb')as file:
        if o.sample:
            feed=b''.join(z for i,z in enumerate(file)if i%o.sample==0)
            src={'input':feed}
        else:src={'stdin':file}
        p=subprocess.run(cmd,**src,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=o.timeout)
    a,s=p.stderr.decode().splitlines()
    n,visits,exact,triple,*_=map(int,s.split())
    assert int(a.split()[0])==basis['stats'][3]
    left=[list(map(int,z.split()))for z in p.stdout.splitlines()]
    assert len(left)==triple and (o.sample or n==near['summary'][3])
    ck=dict(rows=n,head=a,exact=exact,miss=left)
    if not o.sample:lock(d,f't{k}',ck,t,w,o.record,visits=visits,ptx=stamp(o.ptx)if o.ptx else None)
    else:print(k,ck,visits,cpu()-t,time.monotonic()-w,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('--ptx',type=Path)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--groups',default='012345678')
    p.add_argument('--sample',type=int,default=0)
    p.add_argument('--batch',type=int,default=512)
    p.add_argument('--timeout',type=int,default=700)
    for k in ['record','compile','source','make','replay']:p.add_argument('--'+k,action='store_true')
    o=p.parse_args()
    if o.source:(o.work/'f.cu').write_text(source())
    if o.compile:compile(o)
    if o.make:bank(o.work)
    for k in map(int,o.groups):
        if o.make:make(o,k)
        if o.replay:replay(o,k)

