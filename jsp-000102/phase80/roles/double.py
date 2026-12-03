"""Two light cuts of cost ten, all others of cost eleven."""
from itertools import permutations,combinations,product
from ztest import slot,facets
from collections import Counter
def norm(A):
    # All component axes are ordered by first occurrence in this rooted growth
    # but may include the distinguished heavy axis (bit 5).
    dims=[i for i in range(5)if len({x>>i&1 for x in A})>1]
    return min(tuple(sorted(sum(1<<p[k]for k,j in enumerate(dims)if (x^y)>>j&1)
                +((x^y)&32)for x in A))for p in permutations(range(len(dims)))for y in A)
def forms(size=5):
    B={(0,)}
    for _ in range(size-1):
        B={norm([*s,x^1<<i])for s in B for x in s for i in range(6)if x^1<<i not in s}
    return sorted(B)
def test(B,needed=5):
    Y=[{slot(x,k)for x in B}for k in range(5)]
    arm={slot(x,k)for k in (6,7)for x in B}
    def places(k):
        for A in [B,*combinations(B,3)]:
            cost=sum((x^y).bit_count()==1 and (x^y)!=1<<k for x,y in combinations(A,2))
            if cost!=(2 if len(A)==3 else 5):continue
            yield tuple(frozenset(slot(x,i)for x in A if x^1<<i not in A)if i!=k
                        else Y[i]-({slot(x,k)for x in A}if len(A)==3 else set()) for i in range(5))
    options=[list(places(k))for k in range(5)]
    for Z in product(*[sorted(U)for U in Y]):
        if sum(any(all(e in a for e,a in zip(Z,R))for R in list_)for list_ in options)>=needed:
            W=set(Z)|arm
            yield W,len(facets(W))
if __name__=='__main__':
    F=forms();print(len(F))
    print(Counter(d for S in F for w,d in test(S)))
