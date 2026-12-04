from itertools import combinations,product
from functools import lru_cache
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from pysat.formula import IDPool
import sys,time
I=[1<<i for i in range(7)]
core=[0,1,2,3,4,5,8,9]
def q(x):return (x-5)*(x-6)//2
def model(rows,radius=1,pressure=True):
    kind,gone,_,_,rest,caps=rows[0]
    A,need,spare=kind
    core=sorted(set(rows[0][2])|set(sum(need,())))
    C=[];v=IDPool()
    def add(*xs):C.append(list(xs))
    def par(xs,s):
        for m in product([-1,1],repeat=len(xs)):
            if m.count(-1)%2!=s:add(*(a*b for a,b in zip(xs,m)))
    def le(xs,n):
        if len(xs)>n:C.extend(CardEnc.atmost(xs,n,vpool=v,encoding=EncType.seqcounter).clauses)
    @lru_cache(None)
    def T(x):return v.id()
    def B(j,x,i):return slot(j,min(x,x^i),i)
    @lru_cache(None)
    def slot(j,x,i):return v.id()
    S=set(core)
    for _ in range(radius):
        S|={x^i for x in S for i in I}
    E={(min(x,x^i),i)for x in S for i in I}
    waste=[]
    for x,i in sorted(E):
        a,b=T(x),T(x^i)
        for j in range(2):par([a,b,B(j,x,i),B(j+2,x,i)],1)
        g=B(0,x,i)
        if (x,x+i) in A or (x,x+i)in gone:g=-g
        if not spare:add(-a,-b,g,B(1,x,i))
        else:
            waste.append(v.id());add(-a,-b,g,B(1,x,i),waste[-1])
        add(-a,-b,-g,-B(1,x,i))
    for x in range(128):
        for i,k in combinations(I,2):
            if x&(i|k):continue
            P=[(x,i),(x,k),(x+i,k),(x+k,i)]
            if not all(u in E for u in P):continue
            for j in range(2):par([B(j,*u)for u in P],1)
            add(*[B(0,u,w)*(1 if (u,u+w)in A or (u,u+w)in gone else -1)for u,w in P])
    le(waste,spare)
    for a,b in need:add(B(0,a,b^a))
    for a,b in gone:add(-B(0,a,b^a))
    low=1 if max(caps)>=10 else 2
    D={}
    true=v.id();add(true)
    # Thresholds > 2,..,> 7. Encode exact Q with weighted threshold literals.
    charges=[[]for _ in range(5)]
    for x in sorted(S):
        for j in range(4):
            idx=x.bit_count()%2+2*(j%2)
            known=(x in rows[0][3] and j==0)
            if known:rr=[d[x] for _,_,_,d,_,_ in rows]
            else:
                c=rest if j<2 else caps[idx]
                rr=[d for d in range(low,9)if q(d)<=c]
            l,h=min(rr),max(rr)
            u=[true]*(l-low)+[v.id()for _ in range(l,h)]+[-true]*(8-h)
            for a,b in zip(u,u[1:]):add(a,-b)
            D[j,x]=u
            if not known:
                a=[(w if i>=5 else -w) for i,w in enumerate(u,low)for _ in range(abs(i-5))]
                charges[idx if j>=2 else 4].extend(w for w in a if w!=-true)
            f=[T(x)]+[B(j,x,i)for i in I]+[-r for r in u[l-low:h-low]]
            le(f,h);le([-a for a in f],len(f)-h)
    for r,n in zip(charges,[*caps,rest]):le(r,n)
    choices=[]
    for s,b,t,d,h,f in rows:
        assert (s,b,h,f)==(kind,gone,rest,caps)
        z=v.id();choices.append(z)
        for x,a in t.items():add(-z,T(x) if a else -T(x))
        for x,a in d.items():
            for k,r in enumerate(D[0,x],low):add(-z,r if a>k else -r)
    add(*choices)
    # Signed degree field: sum(sign(on)*(neighborDegree - 4)) = 4.
    def land(a,b):
        if b==true:return a
        if b==-true:return -true
        z=v.id()
        add(-a,-b,z);add(a,-z);add(b,-z)
        return z
    for j in range(4):
        for x in (core if pressure else []):
            if not all(x^i in S for i in I):continue
            xs=[]
            for a,b in [(B(j,x,i),D[j,x^i])for i in I]+[(T(x),D[j^2,x])]:
                for n,z in enumerate(b,low):
                    r,h=(a,z)if n>=4 else (-a,-z)
                    xs.extend([land(r,h),-land(-r,h)])
            k=4+8*(8-low)-xs.count(true);xs=[s for s in xs if abs(s)!=true]
            le(xs,k);le([-a for a in xs],len(xs)-k)
    return C,v.top
from boards import groups
if __name__=='__main__':
 from collections import Counter
 start=time.process_time()
 count=Counter()
 for i,a in enumerate(groups()):
    if time.process_time()>start+25:break
    c,n=model(a,int(sys.argv[1]))
    with Solver(name='g4',bootstrap_with=c)as s:
       s.conf_budget(int(sys.argv[2]))
       z=s.solve_limited()
       count[z]+=1
       if z or z is None:print(i,z,end='; ',flush=True)
 print('cpu',time.process_time()-start,count,flush=True)
