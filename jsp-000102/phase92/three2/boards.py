from forms import *
from collections import defaultdict
def q(d):return (d-5)*(d-6)//2
def boards():
    for M,A,full,need in forms():
        m=Counter(sum(M,()))
        nodes=sorted(set(sum(M+A,())))
        par={x:x.bit_count()%2 for x in nodes}
        base=Counter(sum(need,()))
        n={e:sum(e in u for u in full)for e in M}
        W=sum(x*(x-1)//2 for x in m.values())
        for F,Q,p,Y,u in scalars():
            if len(full)!=F:continue
            loss=Q+Y+F-9
            if Q-loss>2+6*p:continue
            spare=(6-Q-p)//2-Y-u
            for bits in product((0,1),repeat=len(nodes)):
                t=dict(zip(nodes,bits))
                if sum(t[x]*t[y]for x,y in M)!=Y or sum(t[x]*t[y]for x,y in A)!=2-u:continue
                z=sum((1-t[x])*(1-t[y])for x,y in M)
                if z>loss:continue
                tt={x:sum(x in e and t[e[0]]*t[e[1]]for e in A)-
                      sum(x in e and t[e[0]]*t[e[1]]for e in M) for x in nodes if t[x]}
                def search(d,k,l):
                    if len(d)<len(nodes):
                        x=nodes[len(d)]
                        for v in range(max(3,base[x]+t[x],4-m[x]),8-m[x]):
                            c=q(v+m[x])
                            if c>l or k<q(v):continue
                            d[x]=v
                            yield from search(d,k-q(v),l-c)
                        d.pop(x,None)
                        return
                    if k>l:return
                    nil=[6+n[(x,y)]+t[x]+t[y]-d[x]-d[y] for x,y in M]
                    if min(nil)<0 or sum(nil)<W: return
                    cost=[sum(q(a)for x,a in d.items()if par[x]==h)for h in(0,1)]
                    for b in range(p+1):
                        hi=1+3*b;lo=1+3*(p-b)
                        if max(cost)>hi:continue
                        cap=hi-cost[1],hi-cost[0],lo,lo
                        # Joined sum of folds: net gain 2 per TT deletion or unoccupied TT;
                        # net loss 2 per TT addition. Count a possible unoccupied TT at every site.
                        penalty=[0,0]
                        for x,a in tt.items():
                            v=d[x]+6+int(k>0)-2*a+2*spare
                            if v<10:penalty[par[x]]+=q(v//2)+q((v+1)//2)
                        if any(w>cap[i]+cap[i+2]for i,w in enumerate(penalty)):continue
                        yield (A,tuple(sorted(need)),spare),M,t,d.copy(),k,cap
                yield from search({},Q,loss-z)
def groups():
    G=defaultdict(list)
    for r in boards():
        kind,m,t,d,k,f=r
        G[kind,m,k,f].append(r)
    return list(G.values())
if __name__=='__main__':
    B=groups();print(len(B),sum(map(len,B)))
    print(Counter((r[0][0][-1],r[0][4])for r in B))
