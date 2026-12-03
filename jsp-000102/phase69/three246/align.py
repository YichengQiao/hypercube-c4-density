from scan import *
from functools import lru_cache
G=load(bank)['graphs']
def decode(ix,m,j,s):
    rem=[i for i in range(6) if i not in (m,j)]+[m,j]
    def conv(v):
        return sum(((v>>a)&1)<<r for r,a in enumerate(rem))^(s<<5)
    E=[set(),set(),set()]
    for i,w in enumerate(G[ix][:6]):
        for t in range(32):
            if w>>t&1:
                d=t+(t>>i<<i)
                x,y=sorted([conv(d),conv(d+2**i)])
                if i==j:E[2].add(x)
                else:E[x//32].add((x%32,y%32))
    return tuple(map(frozenset,E))
@lru_cache(None)
def maps():
    return [tuple(sum((v>>a&1)<<r for r,a in enumerate((*p,4)))^w for v in range(32))
        for p in itertools.permutations(range(4)) for w in range(32)]
def convert(p,u,v):return (p[u],p[v]) if p[u]<p[v] else (p[v],p[u])
def match(ref,b):
    for p in maps():
        if all(convert(p,x,y) in ref for x,y in b[0]):
            yield (frozenset(convert(p,x,y) for x,y in b[1]),frozenset(p[x] for x in b[2]))
def test():
    R=build()
    k=(5,2,44,40,23)
    for o in [(5,3,44,42,22),k]:
        for t in R[k]:
            ref,a,up=decode(*t)
            cases=set((b,v) for x in R[o] for b,v in match(ref,decode(*x)))
            print(o,t,len(cases),Counter((len(a&b),len(up&v))for b,v in cases))
if __name__=='__main__':test()
