from screen import *
import random
def board():
    W=json.load(gzip.open(HERE/'geometry.json.gz'))['words'][0]
    sw=set(W[1])
    edges=[(x,x^(1<<i),((x%2**i).bit_count()%2)^(8*x+i in sw))
           for x in range(256)for i in range(8)if not x>>i&1]
    addr={(x,y):j for j,(x,y,_)in enumerate(edges)}
    fs=[(addr[x,x+a],addr[x+b,x+a+b],addr[x,x+b],addr[x+a,x+a+b])
        for x in range(256)for a in (2**i for i in range(8))for b in (2**i for i in range(8))
        if a<b and not x&(a|b)]
    return W,edges,fs
def discover_spin():
    W,edges,fs=board()
    rng=random.Random(85)
    S=[rng.randrange(2)for _ in range(256)]
    E=[S[x]^S[y]^b for x,y,b in edges]
    inc=[[i for i,(u,v,_)in enumerate(edges)if x in (u,v)]for x in range(256)]
    even=[f for f in fs if sum(E[e]for e in f)%2==0]
    adj=[[f for f in even if any(e in inc[x] for e in f)]for x in range(256)]
    def score(x):
        return sum(E[e]for e in inc[x])-20*sum(all(E[e]for e in f)for f in adj[x])
    for k in range(35000):
        x=rng.randrange(256);before=score(x)
        for i in inc[x]:E[i]^=1
        if score(x)>=before or (k<20000 and rng.randrange(800)==0):
            S[x]^=1
        else:
            for i in inc[x]:E[i]^=1
    print(sum(E),hex(sum(z<<j for j,z in enumerate(S))))
def check(t):
    W,edges,fs=board()
    spin=0x91f5b6b6bae72ec6451c9be1abe2b9ab446bb25ba5ee65149166b64fdcf42954
    E=[((spin>>x)^(spin>>y)^b)&1 for x,y,b in edges]
    counts=Counter(sum(E[e]for e in f)for f in fs)
    op=sum(E[i]==E[j] and E[k]==E[l] and E[i]!=E[k]for i,j,k,l in fs)
    q=0
    for x in range(256):
        d=sum(E[i]for i,(u,v,_)in enumerate(edges)if x in (u,v))
        q+=(d-5)*(d-6)//2
    score=counts[0]-op-q
    assert counts[4]==0 and counts[0]+counts[2]==57
    assert score==3*sum(E)-2048
    print('selected edges',sum(E),'occupancy',[counts[i]for i in range(5)],'opposite',op,'degree charge',q,'score',score)
    # Only the target score is changed in the positive-control engine.
    c=json.load(gzip.open(HERE/'plans.json.gz'))[0][0]
    build(t)
    src=(t/'price.cpp').read_text()
    assert src.count('answer-1-baseline')==1
    (t/'check.cpp').write_text(src.replace('answer-1-baseline',f'answer-({score})-baseline'))
    sp.run(['g++','-std=c++20','-O3','-march=native',t/'check.cpp','-o',t/'price'],check=True)
    r=runprice(t,[W],c)[0]
    assert r[0]>=score and r[-2:]==[1,0]
    print('retained at attained score',r)
if __name__=='__main__':
    if not __debug__:raise SystemExit(2)
    if '--discover'in sys.argv:discover_spin()
    else:
        st=cpu()
        with tempfile.TemporaryDirectory()as tmp:check(Path(tmp))
        print('CPU seconds',round(cpu()-st,3))
