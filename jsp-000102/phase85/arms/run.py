import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'phase82/high'))
from price import *
import price
orig=P
P=Path(__file__).resolve().parent
def build(t):
    price.build(t)
    f=t/'field.cpp'
    s=f.read_text()
    assert s.count('defects==55')==1
    f.write_text(s.replace('defects==55','defects==57'))
    cc(f,t/'field')
def geometry(t):
    s=cpu()
    src=(J/'phase81/axis/upper.cpp').read_text()
    (t/'sh.cpp').write_text(src.replace('deg[x]==4||deg[y]==4','deg[x]>=3||deg[y]>=3'))
    cc(t/'sh.cpp',t/'sh')
    (t/'tri.cpp').write_text((orig/'tri.cpp').read_text().replace('!=110','!=114'))
    cc(t/'tri.cpp',t/'tri')
    w={};stat=[]
    for n in (7,8):
        allw=set()
        for a in range(0,27,2):
            r=run([t/'sh',n,3*n-a//2])
            q=run([t/'tri',n],r.stdout)
            v=[n,a,len(r.stdout.splitlines()),sha(r.stdout),sha(q.stdout),*map(int,q.stderr.split())]
            allw.update(q.stdout.splitlines())
            if v[2]:print(v[:3]+v[-4:],flush=True)
            stat.append(v)
        w[str(2*n+1)]=[list(map(int,x.split()))for x in sorted(allw)]
    print([len(v)for v in w.values()],cpu()-s)
    return dict(checked=dict(stat=stat,words=w),cpu=cpu()-s)
def solve(t,T):
    w=json.loads(gzip.decompress((P/'tri.gz').read_bytes()))['checked']['words'][str(T)]
    s=cpu()
    if T==17:build(t)
    else:
        cc(J/'phase80/connected/mark.cpp',t/'mark')
        assert field.src.count('defects==53')==1
        (t/'field.cpp').write_text(field.src.replace('defects==53','defects==57'))
        cc(t/'field.cpp',t/'field')
    b=run([t/'mark'],''.join(' '.join(map(str,z))+'\n'for z in w).encode()).stdout
    r=run([t/'field',1,24],b).stdout
    total=nodes=0;tail=[]
    for word,v in zip(b.splitlines(),r.splitlines(),strict=True):
        x=list(map(int,word.split()))
        i,k,n,*m=map(int,v.split())
        assert x[:T+2]==[i,k]+w[i] and len(x)==T+2+k and set(m)<=set(x[T+2:])
        if m:tail.append([i,*m])
        total+=k;nodes+=n
    val=dict(count=len(w),roles=total,nodes=nodes,tail=tail,hashes=[sha(b),sha(r)])
    print(T,len(w),total,nodes,len(tail),cpu()-s,flush=True)
    return dict(checked=val,cpu=cpu()-s)
if __name__=='__main__':
    if not __debug__:raise ValueError('no -O')
    with tempfile.TemporaryDirectory() as td:
        t=Path(td);record(P/'tri.gz',geometry(t))
        for T in (15,17):record(P/f'tri-{T}.gz',solve(t,T))
