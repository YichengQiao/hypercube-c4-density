"""Pair the compressed mixed stream; record or verify both complete scans."""
from pathlib import Path
import sys
F=Path(__file__).resolve().parent
# import compare.py with its own join module at the front
sys.path.insert(0,str(F.parent/'near246'))
from compare import code,digest,cpu,subprocess,gzip,json,hashlib,argparse,J,resource
def run(o):
    p=o.work;t=cpu()
    counts=json.loads(gzip.decompress((F/'tree1-0.json.gz').read_bytes()))['checked']
    assert counts['hash']==digest((p/'stream5').read_bytes())
    checks=[]
    for k in (0,1):
        dst=p/f'mixed{k}'
        if not o.import_run:
            cmd=['g++','-std=c++20','-O3','-march=native','-I'+str(J/'phase72/bulk'),'-x','c++','-','-o',p/f'judge{k}']
            device='cpu'
            if o.ptx:
                cmd+=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
                name=['pass','other'][k]+'.ptx';device=o.ptx/name
                assert digest(device.read_bytes())==json.loads((F.parent/'near246/dual.json').read_text())['ptx'][name]
            subprocess.run(cmd,input=code(k).encode(),check=True)
            with (p/'stream5').open('rb')as a,dst.open('wb')as b:
                subprocess.run([p/f'judge{k}',p/'bank','400',device],stdin=a,stdout=b,check=True,timeout=o.seconds)
        sha=hashlib.sha256();n=x=y=0
        with dst.open('rb')as f:
            for ln in f:
                v=ln.split();assert int(v[0])==n
                a,b,c=map(int,v[-3:])
                assert not c
                sha.update(b' '.join(v[-3:])+b'\n')
                n+=1;x+=a;y+=b
        assert n==counts['counts'][-1]
        checks.append([n,x,y,sha.hexdigest()])
    assert checks[0]==checks[1]
    ck=dict(terminal=checks[0],input=counts['hash'])
    out=F/'joined.json'
    print(ck,cpu()-t)
    if o.record:out.write_text(json.dumps(dict(checked=ck,cpu_s=cpu()-t,import_run=o.import_run),indent=2)+'\n')
    else:assert ck==json.loads(out.read_text())['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--ptx',type=Path)
    p.add_argument('--seconds',type=int,default=3600)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--import-run',action='store_true')
    p.add_argument('--record',action='store_true')
    run(p.parse_args())
