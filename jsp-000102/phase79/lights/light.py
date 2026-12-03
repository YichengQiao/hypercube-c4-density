"""All 53/55-defect four-site tie cases for three light cuts."""
from fives import *
def solve(cap=55,mixed=False):
    E={slot(x,k)for x in range(256)for k in range(8)}
    faces={f:i for i,f in enumerate(sorted(set.union(*(facets({s})for s in E))))}
    assert len(faces)==1792
    hit={k:sum(1<<faces[f]for f in facets({k}))for k in E}
    T={slot(x,k)for x in range(4)for k in (5,6,7)if k!=5+int(x!=0)}|{0,1}
    V=[[slot(x,k)for x in range(4,256)if not x>>k&1]for k in [5,6,7]]
    if mixed:
        C=[5,7,7,6]
        W={slot(x,k)for x in range(4)for k in (5,6,7)if k!=C[x]}|{0,1,9,16}
        sig=sum(1<<faces[f] for f in facets(W))
        for a,b in product(*V[:2]):
            s=sig^hit[a]^hit[b]
            if s.bit_count()>cap+7:continue
            for c in V[2]:
                d=(s^hit[c]).bit_count()
                if d<=cap:yield W|{a,b,c},d
        return
    for u,v in [(1,2),(1,3),(3,3)]:
        W=T|{slot(u,2),slot(v,3)}
        sig=sum(1<<faces[f] for f in facets(W))
        for i in range(3):
            for a,b in combinations(V[i],2):
                s=sig^hit[a]^hit[b]
                if s.bit_count()>cap+7:continue
                for c in V[2]:
                    if i==2 and c<=b:continue
                    d=(s^hit[c]).bit_count()
                    if d<=cap:yield W|{a,b,c},d
if __name__=='__main__':print(Counter(d for s,d in solve(59)))
