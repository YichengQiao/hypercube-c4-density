from edge87 import *
from itertools import combinations
from functools import lru_cache
P={0,32}
def links(A):return sum((i^j).bit_count()==1 for i,j in combinations(A,2))
@lru_cache(None)
def opts(k):
 C=[i for i in range(1,64)if i!=32 and not i>>k&1]
 result=[]
 for n in range(4):
    for V in combinations(C,n):
        U=set(V);e=links(P|U)
        if e<1+n:continue
        for X in [set(),{0},{32},P]:
            S=U|X;T=S^P
            result.append((e,V,S,T,links(S),links(T)))
 return result
def check(W,k):
 other=[(n,1-a,1-b)if i!=5 else (n,a,b)for i,(n,a,b)in enumerate(W)]
 n1=sum(map(sum,W));n2=sum(map(sum,other))
 def req(W,S,e,n):
    x=sum(W[k])
    if (n-x+7*len(S)-11)%2:return None
    a=(n-x+7*len(S)-11)//2-e
    nx=11+x+len(S)-2*(W[k][1]*(0 in S)+W[k][2]*(32 in S))
    if nx<15:return None
    for l,(b,c,d) in enumerate(W):
        if l==k:continue
        for o,y in zip([0,32],[c,d]):
            if y and ((o in S)!=((o^(1<<l))in S)):a-=1
    if a>sum(min(y[0],len(S-P))for i,y in enumerate(W)if i!=k):return None
    return a,nx
 for e,V,S,T,es,et in opts(k):
    if 2*31<n1+n2+30+2*(len(V)+2-e):continue
    r=req(W,S,es,n1)
    if r is None:continue
    t=req(other,T,et,n2)
    if t is None:continue
    if r!=t:continue
    yield V,S,r[0],r[1]
if __name__=='__main__':
 for i,W in enumerate(anchors()):
    a=[]
    for k in range(5):
        f=list(check(W,k))
        if not f:break
        a.append(len(f))
    else:print(i,a,W)
