"""Independently regenerate the matching obstructions for the three colour streams."""
import argparse,sys,pathlib,hashlib,gzip,json,resource,tempfile,subprocess,time,struct
from sample import bank
from retry import difficult,retry
D=pathlib.Path(__file__).resolve().parent
C=D.parent/'colors'
sizes={'small':728288,'dom':41583,'exact':24401}
def sha(f):
    with f.open('rb')as fp:return hashlib.file_digest(fp,'sha256').hexdigest()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def meta(mode):
    n=json.load(gzip.open(C/f'n-{mode}.gz'))
    assert sum(x[3] for x in n['rows'])==sizes[mode]
    inp={'n':sizes[mode],'row_sha256':n['export_sha'],'atlas':sha(D.parents[1]/'phase64/census/atlas132.json.gz')}
    inp['code']={f:hashlib.sha256((D/f).read_text().encode()).hexdigest()for f in ('gpu.hpp','alternative.cpp','lower.cu','sample.py')}
    return inp
def match(f,against,size):
    out=bytearray()
    with f.open('rb')as fp:
        if against:g=against.open('rb')
        for i,line in enumerate(fp):
            r=list(map(int,line.split()))
            assert r[0]==i and len(r)==4
            if against:
                v=list(map(int,g.readline().split()))
                assert v[0]==i and len(v)==11 and v[-3:-1]==r[1:3],(i,v,r)
                if v[-1]:assert r[3]==0
            out.extend(struct.pack('<3I',*r[1:]))
        if against:
            assert not g.readline()
            g.close()
    assert len(out)==size*12
    return bytes(out)
def stats(raw,retried):
    a=b=c=0
    for x,y,z in struct.iter_unpack('<3I',raw):
        assert x>=y>=z
        a+=x;b+=y;c+=z
    value=dict(fit85=a,fit36=b,open=0,fits_sha256=hashlib.sha256(raw).hexdigest())
    assert [r[:3]for r in retried]==[[i,x,y]for i,(x,y,z)in difficult(raw).items()]
    assert all(len(r)==4 and 0<=r[3]<64 for r in retried)
    if c:
        value['initial_open']=c
        value['retry']=retried
    return value
def stage(o):
    if not __debug__:raise RuntimeError('assertions required')
    if o.mode is None:
        for mode in sizes:
            q=json.loads((D/(mode+'.json')).read_text())['checked']
            raw=gzip.decompress((D/(mode+'.bin.gz')).read_bytes())
            assert len(raw)==12*sizes[mode] and q=={**meta(mode),**stats(raw,q.get('retry',[]))}
            primary=json.loads((D/'primary.json').read_text())['checked'][mode]
            for k in ('fit85','fit36'):assert q[k]==primary['totals'][k]
            assert primary['input_sha']==q['row_sha256']
            for i,n in primary['exceptions']:assert i not in difficult(raw)
            print(mode,q['n'],q['fit85'],q['fit36'],q['open'])
        return
    mode=o.mode;ctr=cpu();tm=time.monotonic();data=meta(mode)
    with tempfile.TemporaryDirectory() as t:
        folder=pathlib.Path(t)
        path=o.input
        if not path:
            path=folder/'near'
            subprocess.run([sys.executable,'-B',C/'fill.py',mode,'--export',path],check=True)
        assert sha(path)==data['row_sha256']
        ext=folder/'far'
        ext.write_text(''.join(' '.join(map(str,x))+'\n'for x in bank()))
        exe=folder/'scan'
        build=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']if o.ptx else []
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'alternative.cpp',*build,'-o',exe],check=True)
        sout=o.out or folder/'out'
        with path.open('rb')as inf,sout.open('wb')as outf:
            cmd=[exe,ext,'500',o.ptx or 'cpu']
            v=subprocess.run(cmd,stdin=inf,stdout=outf,stderr=subprocess.PIPE,check=True,timeout=o.time)
        n,t,w=v.stderr.decode().strip().splitlines()[-1].split();assert int(n)==sizes[mode]
        raw=match(sout,o.against,int(n))
        closed=retry(difficult(raw),path,ext)
    data.update(stats(raw,closed))
    dst=D/(mode+'.bin.gz')
    if o.record:
        assert o.against
        dst.write_bytes(gzip.compress(raw,compresslevel=3,mtime=0))
    assert raw==gzip.decompress(dst.read_bytes())
    rec=dict(checked=data,ptx=sha(o.ptx)if o.ptx else None,primary_output_sha=sha(o.against)if o.against else None,
             scan_cpu_s=float(t),scan_wall_s=float(w),cpu_s=round(cpu()-ctr,3),wall_s=round(time.monotonic()-tm,3),
             peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=D/(mode+'.json')
    if o.record:f.write_text(json.dumps(rec,indent=2)+'\n')
    assert data==json.loads(f.read_text())['checked']
    print(json.dumps(rec))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=list(sizes),nargs='?')
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--record',action='store_true')
    for k in ('input','ptx','out','against'):p.add_argument('--'+k,type=pathlib.Path)
    p.add_argument('--time',type=int,default=2000)
    stage(p.parse_args())
