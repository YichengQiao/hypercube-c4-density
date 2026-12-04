from itertools import product,combinations,permutations
from collections import Counter,defaultdict
import sys
def q(n):return (n-5)*(n-6)//2
def scalars(F):
 for Q,p,Y,u in product(range(13),range(13),range(5),range(2)):
    if Q+p+2*Y+2*u>12 or Q+p&1 or Q+Y+F<12 or Q>4+6*p:continue
    yield Q,p,Y,u
def slot(i,s):
 return {'L':(0,i),'R':(1,i+1),'P':(i,i+1)}[s]
def kinds(F):
 for l in range(F+1):
    for r in range(min(l,F-l)+1):
        yield 'L'*l+'R'*r+'P'*(F-l-r)
def forms(F):
 if F==2:
    for c in ['L','P']:
        yield 'X'+c,(slot(2,'L'),slot(4,c),slot(2,'P'),slot(2,'R')),{0}
 slots={(x,x+a)for x in range(256)for a in [1,2,4,8,16,32,64]if not x&a}
 used={(0,1)}|{slot(2<<j,s)for s in 'PLR'for j in range(F)}
 slots-=used
 inc=lambda y:{q for q in slots if y in q}
 attach={x:inc(x)for x in range(256)}
 axes=[2<<j for j in range(F,6)]
 maps=[[x-sum(a for a in axes if x&a)+sum(t for a,t in zip(axes,p)if x&a)for x in range(256)]for p in permutations(axes)]
 for k in kinds(F):
    M=tuple(slot(2<<j,s)for j,s in enumerate(k))
    if F==4:yield k,M,set();continue
    stable=[]
    fixed=[2<<j for j in range(F)]
    for perm in permutations(fixed):
        for sign in (0,1):
            q=[(x^sign)-sum(a for a in fixed if x&a)+sum(t for a,t in zip(fixed,perm)if x&a)for x in range(256)]
            if {tuple(sorted((q[x],q[y]))) for x,y in M}==set(M):
                stable+= [[q[j]for j in mp] for mp in maps]
    close=set.union(*(attach[x]for x in sum(M,())))
    seen=set()
    def add(a):
        if a in seen:return False
        for mp in stable:
            seen.add(tuple(sorted(tuple(sorted((mp[x],mp[y])))for x,y in a)))
        return True
    if F==3:
        for e in sorted(slots):
            if add((e,)):yield k,M+(e,),set()
    else:
        for e in sorted(slots):
            for s in sorted(close|attach[e[0]]|attach[e[1]]):
                a=tuple(sorted((e,s)))
                if e!=s and add(a):yield k,M+a,set()
def boards(F):
    for k,m,skip in forms(F):
        yield from rows(F,k,m,skip)
def rows(F,k,m,skip):
    S=list(scalars(F))
    order=Counter(sum(m,()))
    ends=sorted(set(order)|{0,1})
    for Q,p,Y,u in S:
       spare=(12-Q-p)//2-Y-u
       b=Q+Y+F-12
       if Q-b>2+6*p and max(ends)<128:continue
       for col in product((0,1),repeat=len(ends)):
        if int(not(col[0]and col[1]))!=u:continue
        t=dict(zip(ends,col))
        if any((x^128)in t and a!=t[x^128] for x,a in t.items()):continue
        if sum(t[x]*t[y]for x,y in m)!=Y:continue
        B=b-sum(not(t[x]or t[y])for x,y in m)
        if B<0:continue
        line=defaultdict(list)
        for j,(x,y)in enumerate(m):
            line[y].append((x,6+int(j<F and j not in skip)+t[x]+t[y]))
        def gen(d,rest,B):
            if len(d)!=len(ends):
                x=ends[len(d)];c=order[x]
                low=max(4,1+F+t[x])if x<2 else 4
                high=min([7]+[v-d[i]+c for i,v in line[x]])
                for n in range(low,high+1):
                    if q(n)>B or q(n-c)>rest: continue
                    d[x]=n-c
                    yield from gen(d,rest-q(n-c),B-q(n))
                    del d[x]
                return
            if rest>B:return
            cost=[0]*4
            for x,n in d.items():cost[(2 if x>=128 else 0)+(x%128).bit_count()%2]+=q(n)
            for a in range(p+1):
                cap=tuple([1+3*(p-a if i>=2 else a)-cost[i^1]for i in range(4)])
                if min(cap)<0:continue
                if valid(k,m,t,d,rest,cap,spare):yield (k,spare),m,t,d.copy(),rest,cap
        yield from gen({},Q,B)
def valid(k,m,t,d,rest,cap,spare):
    known={(0,1)}|{slot(2<<j,s)for j in range(len(k))for s in 'LRP'}
    cost=[0]*4
    for a in sorted({x%128 for x in t}):
        side=a.bit_count()%2
        tag=t.get(a,t.get(a+128))
        ways=[]
        for x,idx in [(a,side),(a+128,side+2)]:
            feasible=[i for i in range(1,9)if q(i)<=cap[idx]]
            if x in d:
                penalty=12-3*d[x]-rest
                for y,z in d.items():
                    if (x^y)>=128 or (x^y).bit_count()!=1:continue
                    link=min(x,y),max(x,y)
                    penalty+=z-5 if link in m else (6-z if link in known else min(6-z,z-5))
                feasible=[f for f in feasible if penalty+(6-f if tag else f-5)<=0]
            ways.append(feasible)
        mm=sum(1 for x,y in m if a in (x%128,y%128)and t[x]and t[y])
        bound=d.get(a,6+rest)+d.get(a+128,6+rest)+2*(mm+spare-int(a in(0,1)and t[0]and t[1]))
        options=[(q(i),q(j))for i,j in product(*ways)if not tag or i+j<=bound]
        if not options:return False
        for idx in range(2):
            c=side+2*idx
            cost[c]+=min(u[idx]for u in options)
            if cost[c]>cap[c]:return False
    return True
def groups(F=4):
    out=defaultdict(list)
    for h in boards(F):
        k,m,t,d,r,cap=h
        out[k,m,r,cap].append(h)
    return list(out.values())
if __name__=='__main__':
 c=groups(int(sys.argv[1]))
 print(len(c),sum(map(len,c)))
 print(Counter(k for (k,_),*_ in (v[0]for v in c)))
