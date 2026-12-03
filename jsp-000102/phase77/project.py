"""Project necessary opposite-shore constraints onto crossing marks."""
from diag import *
import json
def build(weights,goal=683):
    B=120
    sums=Counter();a={i:-B for i in range(128)}
    W,V=weights
    b=B*(448+len(H)-goal)
    for f,p in W:
        assert type(p)==int and p>0 and 0<=f<672
        for e in ss[f]:sums[e]+=p
        b-=p
    for u,v,p in V:
        assert (u,v)in H and type(p)==int and p>0
        sums[u,v]+=p;a[u]+=p;a[v]+=p;b+=p
    b+=sum(max(0,n-B)for n in sums.values())
    import math
    g=max(1,math.gcd(*a.values()))
    return {i:c//g for i,c in a.items()if c},b//g
def discover(x):
    from charge import setup
    k={e:i for i,e in enumerate(es)}
    h=setup([1]*448,[({k[e]:-1 for e in f},-1)for f in ss]+[({k[u,v]:-1},1-x[u]-x[v])for u,v in sorted(H)])
    h.changeColsCost(448,list(range(448)),[1]*448)
    h.run();p=[round(-120*v)for v in h.getSolution().row_dual]
    return ([[i,j] for i,j in enumerate(p[:672]) if j],
       [[u,v,j]for (u,v),j in zip(sorted(H),p[672:])if j])
def run():
    pool=[];n=0
    for l in (D/'pool.txt').read_text().splitlines():
        V,U,_,z=decode(l.split()[-1])
        assert V==H and z==1366
        w=discover([int(v in U) for v in range(128)])
        if w not in pool:pool.append(w)
        a,b=build(w);assert sum(a.get(v,0)for v in U)>b
        n+=1
    print(len(pool),n)
    (D/'projections.json').write_bytes(json.dumps(pool,separators=(',',':')).encode())
if __name__=='__main__':run()
