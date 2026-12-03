"""Enumerate all five-site equality patterns, with color labels normalized."""
from itertools import combinations,product
from pathlib import Path
from collections import Counter
D=Path(__file__).resolve().parent
def slot(x,i):return (x&~(1<<i))*8+i
def facets(T):
    hit=set()
    for e in T:
        x,i=divmod(e,8)
        for j in range(8):
            if j!=i:hit^={(x&~(1<<j),min(i,j),max(i,j))}
    return hit
def classify(dmin=53):
    F=range(5)
    internal=[(x,y) for x,y in combinations(F,2) if (x^y).bit_count()==1]
    for C in product(range(3),repeat=5):
        if list(dict.fromkeys(C))!=list(range(1+max(C))):continue
        T={slot(x,i+5)for x in F for i in range(3)if i!=C[x]}
        T|={slot(x,(x^y).bit_length()-1) for x,y in internal if C[x]!=C[y]}
        options=[]
        for i in range(3):
            n=2*C.count(i)-sum(i in (C[x],C[y])for x,y in internal)
            E=[slot(x,k)for x in F if C[x]==i for k in range(5) if (x^(1<<k)) not in F]
            options.append(list(combinations(E,n)) if n>=0 else [])
        for Q in product(*options):
            S=T.union(*Q)
            assert len(S)==15
            b=sum(sum(x%8==i for x in S)%2 for i in range(8))
            D=len(facets(S))
            if D>=dmin:yield C,S,D,b
if __name__=='__main__':
    data=Counter()
    with (D/'five.txt').open('w')as f:
        for C,T,d,b in classify():
            data[d,b]+=1
            print(d,b,*sorted(T),file=f)
    print(sum(data.values()),data)
