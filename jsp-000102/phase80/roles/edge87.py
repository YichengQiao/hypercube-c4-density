"""Pair of light cuts 6,7, with pivot edge joining 0 and 32."""
from itertools import product,combinations_with_replacement
from collections import Counter
from ztest import slot
def anchors():
    # Emit W6 counts outside the edge stars and at sites 0,32
    def opts(parity):
        return [(n,a,b)for n,a,b in product(range(3),range(2),range(2))if (n+a+b)%2==parity]
    a=opts(1);b=opts(0)
    for h in (4,5):
        for X0 in combinations_with_replacement(a,h):
            for X1 in ([()]if h==5 else [(p,)for p in b]):
                for z in ([0,2]if h==5 else [1]):
                    X=list(X0+X1)+[(z,0,0)]
                    rest=j,i=10-sum(map(sum,X)),10-sum(n+2-a-b for n,a,b in X[:5])-z
                    if min(rest)<3:continue
                    for ai,bi,aj,bj in product(range(2),repeat=4):
                        if i+2-2*(ai+bi)<5 or j+2-2*(aj+bj)<5:continue
                        if any(sum(s[r]for s in X)+m>3 or 5-sum(s[r]for s in X)+n>3
                               for r,n,m in [(1,ai,aj),(2,bi,bj)]):continue
                        W=X+[(i-ai-bi,1-ai,1-bi),(j-aj-bj,aj,bj)]
                        yield W
if __name__=='__main__':print(len(list(anchors())))
