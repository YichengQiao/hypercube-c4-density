"""The 14-exit case for a shortest three-column repair."""
from pathlib import Path
from collections import Counter
import resource,subprocess,tempfile,time,json,hashlib
def slot(x,i):return 8*(x&~(1<<i))+i
def facets(T):
    S=set()
    for e in T:
        x,i=divmod(e,8)
        for j in range(8):
            if i!=j:S^={(x&~(1<<j),min(i,j),max(i,j))}
    return S
D=Path(__file__).resolve().parent
def rows():
    T={slot(x,i)for x in range(5)for i in (5,6,7)}
    E={slot(x,i)for x in range(256)for i in(5,6,7)}
    for x in (0,1,3,4):
        for e in sorted(E-T):
            W=(T-{slot(x,5)})|{e}
            d=len(facets(W))
            if d>=53:yield x,d,sorted(W)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("requires assertions")
    start=time.process_time()
    A=list(rows())
    forms=Counter((x,d)for x,d,w in A)
    assert forms=={(3,53):329,(0,55):328,(1,53):328,(0,53):35}
    core={slot(x,k)for x in range(5)for k in range(8)}
    F=set.union(*(facets({e})for e in core))
    meeting=Counter(len(facets(set(w)-core)&F)for x,d,w in A)
    assert meeting=={0:900,1:120}
    source=D/'zero.cpp'
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'zero'
        subprocess.run(['g++','-std=c++20','-O3','-march=native',str(source),'-o',str(exe)],check=True)
        data=[list(map(int,l.split()))for l in subprocess.check_output([exe]).splitlines()]
    assert data==[[0,0,71736,0,0],[0,1,0,0,0],[1,0,174220,628,0],[1,1,516,0,0],[3,0,171464,550,0],[3,1,192,0,0]]
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    print(json.dumps(dict(source_normalized_sha=hashlib.sha256(source.read_text().encode()).hexdigest(),
        forms=[[x,d,n]for(x,d),n in forms.items()],meeting=meeting,tests=data,
        cpu_s=time.process_time()-start+c.ru_utime+c.ru_stime,
        peak_process_kib=max(c.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),indent=2))
