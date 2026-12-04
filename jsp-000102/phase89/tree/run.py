from pathlib import Path
import sys,subprocess as sp,gzip,json,hashlib
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'vertical'))
from density import prep,roll
def main(t):
    st=roll.geo.cpu();t.mkdir(parents=True,exist_ok=True)
    if '--reuse' not in sys.argv:prep(t)
    sp.run(['g++','-O3','-std=c++20','-march=native',D/'tree.cpp','-o',t/'tree'],check=True)
    p=sp.run([t/'tree','all'],capture_output=True,check=True)
    raw=p.stdout.splitlines(keepends=True)
    v=[list(map(int,r.split()))for r in p.stderr.splitlines()]
    assert sum(z[-1]for z in v)==len(raw)
    out=[]
    for k in range(0,len(raw),8192):
        out.append(roll.body(t,raw[k:k+8192],k))
    assert not any(l[-1]for u in out for l in u[-1])
    a=dict(groups=v,sha=hashlib.sha256(p.stdout).hexdigest(),masks=sum(z[2][1] for z in out),deeper=sum(len(z[-1]) for z in out))
    print(a,roll.geo.cpu()-st)
    f=D/'ledger.json.gz'
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=[a,out],cpu=roll.geo.cpu()-st)).encode(),mtime=0))
    else:assert json.load(gzip.open(f))['checked']==[a,out]
if __name__=='__main__':
    if not __debug__:raise ValueError
    main(Path(sys.argv[1]).resolve())
