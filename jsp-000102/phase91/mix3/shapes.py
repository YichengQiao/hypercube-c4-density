from itertools import combinations,product
from collections import Counter
I=[1<<i for i in range(7)]
def q(x):return (x-5)*(x-6)//2
def role(s,i):
    return {'P':(i,i+1),'L':(0,i),'R':(1,i+1)}[s]
def shapes():
 for k in ['PPP','LPP','LRP','LLP','LLR','LLL','PP','LP','LL','LR']:
    a=tuple(role(s,i) for s,i in zip(k,[2,4,8]))
    if len(k)==3:yield k,a;continue
    full={role(s,i)for i in [2,4]for s in 'PLR'}|{(0,1)}
    for edge in sorted({tuple(sorted((x,x^i)))for e in a for x in e for i in I[:4]}-full):
        yield k,a+(edge,)
def boards():
 for k,rem in shapes():
    F=len(k)
    m=Counter(x for e in rem for x in e)
    nodes=sorted({0,1}|set(m))
    for Q,Y,p in [(7,0,1),(5,1,1),(6,0,2),(4,2,0)]:
        budget=Q+Y+F-9
        if budget<0:continue
        for color in product(range(2),repeat=len(nodes)-2):
            t=dict(zip(nodes,(1,1,*color)))
            if sum(t[a]*t[b]for a,b in rem)!=Y:continue
            left=budget
            def gen(d,c,l):
                if len(d)<len(nodes):
                    i=nodes[len(d)]
                    for g in range(4,8):
                        v=g-m[i]
                        if q(g)>l or c+q(v)>Q:continue
                        if i<2 and g<2+F:continue
                        d[i]=v
                        yield from gen(d,c+q(v),l-q(g))
                        del d[i]
                    return
                if Q-c>l:return
                nil=[6+int(b<F)+t[i]+t[j]-d[i]-d[j]for b,(i,j)in enumerate(rem)]
                if min(nil)<0:return
                cost=[sum(q(a)for x,a in d.items()if x.bit_count()%2==h)for h in range(2)]
                for b in range(p+1):
                    hi=1+3*b;lo=1+3*(p-b)
                    if max(cost)>hi:continue
                    cap=[hi-cost[1],hi-cost[0],lo,lo]
                    yield k,rem,t,d.copy(),Q-c,cap
            yield from gen({},0,left)
if __name__=='__main__':
    B=list(boards());print(len(B),Counter(k for k,*_ in B))
