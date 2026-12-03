"""A fixed near layer against all aligned far layers."""
from pathlib import Path
import sys,time,json,subprocess,tempfile,hashlib,resource
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase85/q5'))
from neighbors import graph
sys.path.insert(0,str(D.parents[2]/'verification'))
from verify import audit
def slots(g):
    for i in range(7):
        for k in range(64):
            if g>>(i*64+k)&1:
                x=k%2**i+k//2**i*2**(i+1)
                yield x,x+2**i
def stream(edges):return ''.join('%d %d\n'%tuple(x)for x in edges).encode()
def work(d):
    st=time.process_time()
    F=[list(slots(g))for g in graph()]
    orig=[list(map(int,x.split()))for x in (D/'670.edges').read_text().splitlines()]
    assert audit(orig,8,670)['accepted']
    lower=[p for p in orig if max(p)<128]
    assert len(lower)==297 and audit(lower,7,297)['direction_counts_lsb_first']==[38,40,41,41,43,43,51]
    for w in F:
        z=audit([list(p)for p in w],7,301)
        assert z['accepted'] and z['direction_counts_lsb_first']==[47,45,44,44,42,42,37]
    subprocess.run(['g++','-march=native','-O3','-std=c++20',D/'joins.cpp','-o',d/'join'],check=True)
    y=subprocess.run([d/'join'],input=stream(lower)+b''.join(map(stream,F)),capture_output=True,check=True)
    counts={i:n for i,n in enumerate(map(int,y.stderr.split()))if n}
    k,s,t,n,*cross=map(int,y.stdout.splitlines()[-1].split())
    assert sum(counts.values())==77*512 and n==max(counts)==len(cross)
    def mv(x):
        p=[0,1,2+(s&1),3-(s&1),4+(s>>1),5-(s>>1),6]
        return 128+(sum(1<<i for j,i in enumerate(p)if x>>j&1)^t)
    E=sorted(lower+[[x,x+128]for x in cross]+[sorted((mv(a),mv(b)))for a,b in F[k]])
    result=audit(E,8,598+n)
    assert result['accepted'] and result['direction_counts_lsb_first']==[85]*6+[88,n]
    obj=json.loads(json.dumps(dict(frame=[k,s,t],hist=counts,graph=result)))
    f=D/'max.json';b=D/'best.edges'
    print(counts,k,s,t,n)
    if '--record'in sys.argv:
        b.write_bytes(stream(E))
        f.write_text(json.dumps(dict(checked=obj,cpu=time.process_time()-st+sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2])),indent=2)+'\n')
    else:assert json.loads(f.read_text())['checked']==obj and b.read_bytes()==stream(E)
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as t:work(Path(t))
