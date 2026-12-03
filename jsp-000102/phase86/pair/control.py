"""Verify a primal and dual certificate for every tested physical orientation."""
from maximize import *
from collections import Counter
def check(t):
    st=time.process_time()
    src=(D/'joins.cpp').read_text().replace("if(q<=best)continue;","").replace("cout<<endl;",'''for(int x=0;x<128;x++)
        if(m[x]>x)cout<<" "<<x<<" "<<m[x];
        cout<<"\\n";''')
    F=list(map(lambda r:list(slots(r)),graph()))
    x0=[tuple(map(int,x.split()))for x in (D/'670.edges').read_text().splitlines()]
    L={p for p in x0 if max(p)<128}
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',t/'matcher'],input=src.encode(),check=True)
    cert=subprocess.run([t/'matcher'],input=stream(sorted(L))+b''.join(map(stream,F)),capture_output=True,check=True).stdout
    seen=set();s=Counter()
    for row in cert.splitlines():
        k,j,v,q,*proof=map(int,row.split())
        assert 0<=k<77 and 0<=j<4 and 0<=v<128 and (k,j,v)not in seen
        seen.add((k,j,v));s[str(q)]+=1
        T=list(range(128))
        for i,b in ((1,2),(2,4)):
            if j&i:
                m=3<<b
                T=[z^m if z&m not in (0,m)else z for z in T]
        K=set()
        for a,b in F[k]:
            x,y=T[a]^v,T[b]^v
            if x>y:x,y=y,x
            if (x,y) in L:K.add((x,y))
        A=set(proof[:q]);R=proof[q:]
        assert len(A)==q and min(A)>=0 and max(A)<128
        assert all(not(a in A and b in A)for a,b in K)
        assert len(set(R))==len(R)==2*(128-q)
        assert all(p in K for p in zip(R[::2],R[1::2]))
    assert len(seen)==77*512 and dict(s)==json.loads((D/'max.json').read_text())['checked']['hist']
    print(len(seen),'complete matching certificates',len(cert),hashlib.sha256(cert).hexdigest(),round(time.process_time()-st+sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2]),3),'CPU seconds')
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as t:check(Path(t))
