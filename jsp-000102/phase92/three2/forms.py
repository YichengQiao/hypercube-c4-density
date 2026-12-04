"""Normalized geometry. M[0] has two different full squares; A supplies one edge on each."""
from itertools import combinations,product
from collections import Counter
axes=[1<<i for i in range(7)]
def edge(x,i):return (min(x,x^i),max(x,x^i))
def square(e,i):
    x,y=e
    return (e,edge(x,i),edge(y,i),edge(x^i,x^y))
def squares(e):
    for i in axes:
        if i!=e[0]^e[1]:yield square(e,i)
def norm(edges):
    # At most two new axes: first occurrence on second deletion, then third.
    mask=7
    for x,y in edges:
        mask|=x|y
        if mask&(mask+1):return False
    return True
def forms():
    e=(0,1)
    base=square(e,2),square(e,4)
    fixed=set(base[0]+base[1])
    for s,t in [(1,1),(1,2),(1,3),(3,3)]:
        A=base[0][s],base[1][t]
        near=sorted({b for a in A for u in squares(a)for b in u}-fixed)
        seen=set()
        for f in near:
            if not norm([f]):continue
            # Include both other paid deletions and unpaid neighbors.
            for g in sorted((set(near)|{edge(x,i) for x in e+f for i in axes})-fixed-{f}):
                if not norm([f,g]):continue
                key=tuple(sorted((f,g)))
                if key in seen:continue
                seen.add(key)
                M=e,f,g
                pairs=[u for b in M[1:] for u in squares(b)
                         if any(a in u for a in A)and sum(m in u for m in M)==1]
                for n in range(2,len(pairs)+1):
                    for add in combinations(pairs,n):
                        full=base+add
                        need={b for u in full for b in u}-set(M)
                        bad=False
                        for b in need|set(M):
                            for u in squares(b):
                                if all(z in need or z in M for z in u):
                                    if sum(z in need for z in u)%2!=1 or all(set(u)!=set(v)for v in full):bad=True;break
                            if bad:break
                        if not bad:yield M,A,full,need
def scalars():
    for F,Q,p,Y,u in product(range(4,7),range(7),range(7),range(4),range(3)):
        if Q+Y+F>=9 and Q+p+2*(Y+u)<=6 and Q<=4+6*p and (Q+p)%2==0:
            yield F,Q,p,Y,u
if __name__=='__main__':
    print(Counter((len(f),len(set(sum(m+a,()))))for m,a,f,w in forms()))
