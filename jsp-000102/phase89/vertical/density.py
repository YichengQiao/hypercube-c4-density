from pathlib import Path
import sys,gzip,json,itertools,resource,hashlib
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase87/prior'))
import roll
def prep(t):
    roll.mk(t)
    roll.fieldmake(t)
    (t/'switch').replace(t/'reference')
    roll.compile(t)
    sys.path.insert(0,str(D.parents[1]/'phase88/flat'))
    import fast
    fast.build(t)
    (t/'switch').replace(t/'slow')
    (t/'fast').replace(t/'switch')
def work(t,name):
    start=roll.geo.cpu()
    if '--reuse'not in sys.argv:prep(t)
    f=t/f'{name}.txt'
    counts,h=json.loads((D/f'{name}.json').read_bytes())['checked']
    n=counts[-1]
    sha=hashlib.sha256();out=[]
    with f.open('rb')as fp:
        for i in range(0,n,8192):
            w=list(itertools.islice(fp,8192));assert len(w)==min(8192,n-i)
            sha.update(b''.join(w))
            r=roll.body(t,w,i)
            out.append(r)
            if i%81920==0:print(name,i,n,sum(u[2][1]for u in out),roll.geo.cpu()-start,flush=True)
        assert not fp.read()
    assert sha.hexdigest()==h
    rep=dict(checked=out,cpu=roll.geo.cpu()-start,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    p=D/(name+'.gz')
    if '--record' in sys.argv:p.write_bytes(gzip.compress(json.dumps(rep).encode(),mtime=0))
    else:assert json.load(gzip.open(p))['checked']==out
    assert not any(l[-1]for u in out for l in u[-1])
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    work(Path(sys.argv[1]),sys.argv[2])
