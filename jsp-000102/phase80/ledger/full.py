"""All-profile physical checks of the five historical lists. No quotient is used here."""
from pathlib import Path
import sys,tempfile,subprocess,json,gzip,hashlib,time,resource
from zipfile import ZipFile
D=Path(__file__).resolve().parent
ROOT=D.parents[1]
sys.path[:0]=[str(ROOT/'phase80/connected'),str(ROOT/'phase59/charts')]
import field
from merge import SOURCES
from collections import Counter

def sha(s):return hashlib.sha256(s).hexdigest()
def check(t,name,buf):
    rows=[list(map(int,r.split())) for r in buf.splitlines()]
    for row in rows:
        assert len(row)==len(set(row))==15
        odd=set()
        for e in row:
            x,i=divmod(e,8)
            assert 0<=x<256 and not x>>i&1
            odd^={(x&~(1<<j),min(i,j),max(i,j))for j in range(8)if j!=i}
        assert len(odd)==53
    def run(f,opts,data):
        raw=''.join(' '.join(map(str,r))+'\n'for r in data).encode()
        out=subprocess.run([str(t/f),*opts],check=True,input=raw,capture_output=True)
        return [list(map(int,r.split()))for r in out.stdout.splitlines()],sha(out.stdout)
    ar,a=run('altmarks',['1'],[[i,*s]for i,s in enumerate(rows)])
    assert [r[0]for r in ar]==list(range(len(rows))) and all(len(r)-3==r[2]for r in ar)
    br,b=run('field',['1','20'],[[i,n,*rows[i],*q]for i,_,n,*q in ar if n])
    assert [(r[0],r[1])for r in br]==[(r[0],r[2])for r in ar if r[2]]
    live=[r for r in br if len(r)>3]
    stats=[len(rows),sum(r[1]for r in ar),sum(r[2]for r in ar),len(br),sum(r[2]for r in br)]
    print(name,stats,len(live),flush=True)
    return dict(sha256=sha(buf),counts=stats,roles=a,field=b,live=live)
def run(record):
    if not __debug__:raise RuntimeError('Assertions required')
    start=time.process_time()
    prev=json.loads((ROOT/'phase59/charts/coverage.json').read_bytes())['sha256_uncompressed']
    res={}
    with tempfile.TemporaryDirectory() as td:
        t=Path(td)
        subprocess.run(['g++','-std=c++20','-O3','-march=native',str(ROOT/'phase79/lights/altmarks.cpp'),'-o',str(t/'altmarks')],check=True)
        field.make(t)
        for name,path in SOURCES.items():
            if path.exists():raw=path.read_bytes()
            else:
                with ZipFile(ROOT/'phase59/upstream/support.zip')as z:raw=z.read(path.relative_to(ROOT.parent).as_posix())
            buf=gzip.decompress(raw)
            assert sha(buf)==prev[name]
            res[name]=check(t,name,buf)
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    obj=dict(checked=res,cpu_s=time.process_time()-start+child.ru_stime+child.ru_utime,
             peak_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,child.ru_maxrss))
    if record:(D/'checked.json').write_text(json.dumps(obj,indent=2)+'\n')
    else:assert json.loads((D/'checked.json').read_bytes())['checked']==res
if __name__=='__main__':run('--record'in sys.argv)
