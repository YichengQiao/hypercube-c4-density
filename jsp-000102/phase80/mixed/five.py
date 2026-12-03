from itertools import combinations,product
from collections import Counter
from test import links
def slot(a,i):return 8*(a&~(1<<i))+i
def faces(e):
    a,i=divmod(e,8)
    for j in range(8):
        if j!=i:yield (a & ~(1<<j),min(i,j),max(i,j))
def generate():
    for t in combinations(range(8,64,8),4):
        S={0,*t}
        if links(S)!=5:continue
        W={slot(0,i)for i in [0,1,2,7]}|{slot(a,i)for a in t for i in (6,7)}
        cols=[[slot(a,i)for a in t if a^(1<<i)not in S]for i in (3,4,5)]
        for z in product(*cols):
            B=W|set(z)
            D=sum(u%2 for u in Counter(f for e in B for f in faces(e)).values())
            yield D,B,S
if __name__=='__main__':print(Counter(d for d,_,_ in generate()))
