import sys,types
from pathlib import Path
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'phase82/high'))
from geometry import record,cc,cpu,J,run,sha,sp,tempfile,gzip,json
import geometry as base
def main(t):
    st=cpu()
    q=base.P
    cc(J/'phase81/axis/upper.cpp',t/'seed')
    (t/'one.cpp').write_text((q/'one.cpp').read_text().replace('54-a','56-a').replace('==110','==114'))
    cc(t/'one.cpp',t/'one')
    src=(q/'minimal.cpp').read_text().replace('assert(len>=17);','if(len<17)ok=false;').replace('int deg[256]','bool ok=true;int deg[256]').replace('cases++;','cases++;cout<<ok<<"\\n";')
    (t/'min.cpp').write_text(src)
    cc(t/'min.cpp',t/'min')
    z=J/'phase82/mid/key.cpp'
    (t/'key.cpp').write_text(z.read_text().replace('55>', '57>').replace('==55','==57'))
    cc(t/'key.cpp',t/'key')
    W=[];info=[]
    for a in (26,28,30):
        n=8 if a<=26 else 9
        raw=run([t/'seed',n,3*n-(a if n==8 else 56-a)//2]).stdout
        ret=run([t/'one',a],raw)
        res=run([t/'min'],ret.stdout).stdout.splitlines()
        assert len(ret.stdout.splitlines())==len(res)-1
        for v,r in zip(res[:-1],ret.stdout.splitlines(),strict=True):
            assert v in (b'0',b'1')
            if v==b'1':W.append(r)
        info.append([a,sha(raw),sha(ret.stdout),ret.stderr.decode().strip(),len(W)])
    b=run([t/'key'],b''.join(b'1 17 '+r+b'\n' for r in W)).stdout
    words={}
    for k,r in zip(map(int,b.split()),W,strict=True):words.setdefault(k,list(map(int,r.split())))
    print(len(W),len(words),cpu()-st)
    return dict(checked=dict(info=info,words=list(words.values()),keys=sha(b)),cpu=cpu()-st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as td:record(P/'words.gz',main(Path(td)))
