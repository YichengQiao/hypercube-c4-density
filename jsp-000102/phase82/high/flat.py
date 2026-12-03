"""Minimum crossing three, zero vertical edits, nearest distance 17."""
from geometry import *
def go(t):
    start=cpu()
    cc(J/'phase81/axis/upper.cpp',t/'seed')
    cc(P/'z0.cpp',t/'z0')
    src=(P/'minimal.cpp').read_text().replace('assert(len>=17);','if(len<17)ok=false; if(!ok)return;').replace('int deg[256]','bool ok=true;int deg[256]').replace('cases++;','cases++;cout<<ok<<"\\n";')
    (t/'min.cpp').write_text(src);cc(t/'min.cpp',t/'min')
    # Independently bound the horizontal syndrome from below for size n, degree at most three.
    src=(J/'phase81/axis/upper.cpp').read_text()
    (t/'sh.cpp').write_text(src.replace('deg[x]==4||deg[y]==4','deg[x]>=3||deg[y]>=3'))
    cc(t/'sh.cpp',t/'sh')
    info=[];wordset=set()
    for m in (9,10):
        n=17-m
        for b in range(0,53,2):
            if b>2*m+10:
                assert not run([t/'sh',n,3*n-(52-b)//2]).stdout
                continue
            raw=run([t/'seed',m,3*m-b//2]).stdout
            if not raw:continue
            q=run([t/'z0',m,b],raw)
            r=run([t/'min'],q.stdout).stdout.splitlines()
            cur=[x for x,v in zip(q.stdout.splitlines(),r[:-1],strict=True)if v==b'1']
            wordset.update(cur)
            print(m,b,len(cur),len(wordset),cpu()-start,flush=True)
            info.append([m,b,sha(raw),sha(q.stdout),list(map(int,q.stderr.split())),len(cur),list(map(int,r[-1].split()))])
    K={}
    for w in sorted(wordset):
        l=list(map(int,w.split()))
        f=classes.chart(l)
        if f not in K:K[f]=l
    print(len(K),cpu()-start,flush=True)
    return dict(checked=dict(info=info,words=list(K.values())),cpu=cpu()-start)
if __name__=='__main__':
    if not __debug__:raise ValueError('no -O')
    with tempfile.TemporaryDirectory()as td:record(P/'flat.gz',go(Path(td)))

