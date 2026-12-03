"""Enumerate all nonempty pivots for a pair of tens with five elevens."""
from itertools import product,combinations_with_replacement,combinations
from functools import lru_cache
from pathlib import Path
import sys,json,time,resource
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'roles'))
from double import forms,test
from ztest import slot

def anchors(m):
    # Column records are (remote count, boundary bit(s)) at 0, then 32.
    if m==1:
        # Swap 6,7 if needed so that 5 is an unmarked spoke in R6.
        for X in product(range(4),repeat=6):
            if sum(X) not in(1,3)or X[0]>X[1]or X[1]>X[2]or X[3]>X[4]:continue
            r=7-sum(X)
            yield [(n,int(i<3))for i,n in enumerate(X)]+[(r,1),(r,0)]
    else:
        kinds=list(product(range(3),range(2),range(2)))
        for first in combinations_with_replacement(kinds,5):
            for z in range(3):
                X=list(first)+[(z,0,0)]
                j=10-sum(map(sum,X))
                i=10-sum(n+2-a-b for n,a,b in first)-z
                if min(i,j)<3 or i%2==0:continue
                for ai,bi,aj,bj in product(range(2),repeat=4):
                    if i+2-2*(ai+bi)<5 or j+2-2*(aj+bj)<5:continue
                    if any(sum(s[r]for s in X)+v>3 or 5-sum(s[r]for s in X)+u>3
                           for r,u,v in [(1,ai,aj),(2,bi,bj)]):continue
                    yield X+[(i-ai-bi,1-ai,1-bi),(j-aj-bj,aj,bj)]

def links(A):return sum((i^j).bit_count()==1 for i,j in combinations(A,2))
def run(m):
    P={0}if m==1 else {0,32}
    @lru_cache(None)
    def opts(k):
        C=[a for a in range(64)if a not in P and not a>>k&1]
        out=[]
        for n in range(6-m):
            for V in combinations(C,n):
                U=set(V);e=links(P|U)
                if e<m+n-1:continue
                for X in ([set(),P] if m==1 else [set(),{0},{32},P]):
                    S=U|X;T=S^P
                    out.append((e,U,S,T,links(S),links(T)))
        return out
    def domain(W,k):
        other=[(a,*[1-b for b in y])if m==1 or i!=5 else (a,*y)
               for i,(a,*y)in enumerate(W)]
        n1=sum(map(sum,W));n2=sum(map(sum,other))
        def require(Q,S,e,n):
            x=sum(Q[k])
            if (n-x+7*len(S)-11)%2:return None
            a=(n-x+7*len(S)-11)//2-e
            nx=11+x+len(S)-2*sum(b for o,b in zip((0,32),Q[k][1:]) if o in S)
            if nx<15:return None
            for l,row in enumerate(Q):
                if l==k:continue
                for o,b in zip((0,32),row[1:]):
                    if b and ((o in S)!=((o^(1<<l))in S)):a-=1
            if a>sum(min(y[0],len(S-P))for i,y in enumerate(Q)if i!=k):return None
            return a,nx
        for e,U,S,T,es,et in opts(k):
            if 2*31<n1+n2+30+2*(len(U)+m-e):continue
            r=require(W,S,es,n1)
            if r is not None and require(other,T,et,n2)==r:yield U,S,r[0]
    def valid(j,k,A,B,W):
        U,S,a=A; V,T,b=B
        if len(S^T)>6:return False
        for x,y,l in [(S,T,6),(S^P,T^P,7)]:
            F=x|y;E=links(F)
            Q=sum((u^v)in (1<<j,1<<k,1<<l)for u,v in combinations(F,2))
            if 5*len(F)-2*E+Q>17 or 7*len(F)-2*E>32 or len(F)-E+Q>2:return False
        def tie(l):
            return len({slot(x,l)for x in U if (x^1<<l)not in S|P}
                      &{slot(x,l)for x in V if (x^1<<l)not in T|P})
        return a+b<=sum(n+(min(n,tie(l))if l not in (j,k)and n else 0)
                         for l,(n,*_)in enumerate(W))
    rows=list(anchors(m));count=[0]*6
    def solve(W):
        R=[list(domain(W,k))for k in range(5)]
        if any(not x for x in R):return
        def go(j,A):
            count[j]+=1
            if j==5:raise AssertionError((W,A))
            for t in R[j]:
                if all(valid(j,k,t,u,W)for k,u in enumerate(A)):
                    go(j+1,[*A,t])
        go(0,[])
    for W in rows:solve(W)
    return len(rows),count
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    start=time.process_time()
    shapes=forms(5)
    assert len(shapes)==15 and not any(list(test(S))for S in shapes)
    a,b=run(1),run(2)
    assert a[0]==20 and b[0]==168
    print(json.dumps(dict(empty=len(shapes),one=a,edge=b,survivors=0,
          cpu_s=time.process_time()-start,peak_process_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)))
