"""Compute the directional defects of the signed two-step matrix."""
from price import *
H,T,tt,z=decode((D/'both.txt').read_text().split()[-1])
def sig(u,v):return 1 if (min(u,v),max(u,v)) in H else -1
d=[sum(v in e for e in H)for v in range(128)]
def q(j):return (j-5)*(j-6)//2
def data(r):
    X={i for i in range(128) if i.bit_count()%2==r}
    U={};adj={v:set()for v in X}
    for s in ss:
        if len(set(s)&H)%2:continue
        a,b=sorted({i for e in s for i in e if i in X})
        k=a^((a^b)&-(a^b));U[a,b]=sig(a,k)*sig(k,b);adj[a].add(b);adj[b].add(a)
    todo=set(X);cuts=[]
    while todo:
        vs={min(todo)}
        while (w:=vs|set().union(*(adj[u]for u in vs)))!=vs:vs=w
        cuts.append(sorted(vs));todo-=vs
    return X,U,cuts
def test():
    for r in (0,1):
        X,U,cs=data(r)
        print(Counter(map(len,cs)))
        print(Counter((g,*sorted((d[a],d[b])))for (a,b),g in U.items()))
        print(sum(-g for (a,b),g in U.items()if (a in T)!=(b in T)),sum(q(d[u]+(u in T)) for u in X))
if __name__=='__main__':test()
