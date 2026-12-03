"""All mixed triples of costs 10,10,10, allowing any number of defects."""
from fives import *
def solve():
    C=[5,7,7,6]
    A={0,1,9,16}
    W={slot(x,k)for x in range(4)for k in (5,6,7)if k!=C[x]}|A
    hits=set.union(*(facets({e})for e in W))
    bounds=[0]
    for r in range(1,8):
        bounds.append(max(len(facets(W-set(J))&set.union(*(facets({e})for e in J)))
                          for J in combinations(W,r)if len(A&set(J))%2))
    assert bounds==[0,3,6,9,11,12,13,13]
    assert [(r,o)for r in range(5,8)for o in range(4)
            if bounds[r-o]+o*(3-o)+3>=1+3*r]==[(5,1)]
    v=[[]for _ in range(3)]
    for k in (5,6,7):
        for x in range(4,256):
            if x>>k&1:continue
            e=slot(x,k)
            sites=facets({e})
            assert len(sites&hits)<=1
            if sites&hits:v[k-5].append((e,sites))
    assert list(map(len,v))==[17,17,14]
    for Q in product(*v):
        if sum(bool((a&b)-hits)for (_,a),(_,b)in combinations(Q,2))<2:continue
        yield W|{e for e,a in Q}
if __name__=='__main__':print(len(list(solve())))
