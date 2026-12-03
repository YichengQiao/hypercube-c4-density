"""Sample the two-pass scan, then compare CPU placement algorithms."""
import os,sys,time,pathlib,tempfile,subprocess,json,hashlib,resource,gzip,argparse
from audit import D,audit
def sha(b):return hashlib.sha256(b).hexdigest()
def clock():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime+time.process_time()
def go(opts):
    out=D/'sample.json.gz'
    def read():return json.loads(gzip.decompress(out.read_bytes()))
    start=clock();s=time.monotonic()
    def text(n):return subprocess.check_output([sys.executable,'-B',D/'sample.py',str(n)])
    raw=text(5000);layers=text('bank')
    tag={'input_sha256':sha(raw),'layers_sha256':sha(layers)}
    if not opts.record:
        prior=read()['checked']
        for k in tag:assert tag[k]==prior[k]
    raw=raw.decode().splitlines()
    picks=list(range(0,5000,79))
    n=len(raw);assert n==5000
    with tempfile.TemporaryDirectory()as tmp:
        atlas=pathlib.Path(tmp,'bank')
        atlas.write_bytes(layers)
        def scan(gpu,rows):
            exe=pathlib.Path(tmp,'go')
            flags=['-DGPU','-I'+opts.include,'-L/usr/lib/wsl/lib','-lcuda']if gpu else []
            subprocess.run(['g++','-std=c++20','-march=native','-O3',D/'scan.cpp',*flags,'-o',exe],check=True)
            r=subprocess.run([exe,atlas,'500',opts.ptx or 'cpu'],input='\n'.join(rows)+'\n',capture_output=True,text=True,check=True,timeout=opts.time)
            cases,cs,ws=r.stderr.strip().splitlines()[-1].split();assert len(rows)==int(cases)
            res=[list(map(int,row.split()))for row in r.stdout.splitlines()]
            assert len(res)==len(rows) and all(len(c)==11 and c[0]==i for i,c in enumerate(res))
            return res,{'scan_cpu_s':float(cs),'scan_wall_s':float(ws)}
        subset=[raw[i]for i in picks]
        if opts.record or opts.full:
            full,cost=scan(bool(opts.ptx),raw)
        else:
            full,cost=prior['rows'],{}
        partial,ctrl=scan(False,subset)
    assert all(c[1:]==full[i][1:]for c,i in zip(partial,picks,strict=True))
    audit(subset,partial)
    tag.update(rows=full,total=list(map(sum,zip(*full)))[1:],control_ids=picks)
    assert tag['total'][-1]==0
    rec=dict(checked=tag,ptx_sha256=sha(pathlib.Path(opts.ptx).read_bytes())if opts.ptx else None,measured=cost,
             cpu_s=round(clock()-start,3),wall_s=round(time.monotonic()-s,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(tag['total'],{k:v for k,v in rec.items()if k!='checked'})
    if opts.record:out.write_bytes(gzip.compress(json.dumps(rec).encode(),mtime=0))
    assert tag==read()['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--ptx')
    p.add_argument('--time',type=int,default=480)
    for k in ('record','full'):p.add_argument('--'+k,action='store_true')
    go(p.parse_args())
