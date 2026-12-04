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
    (kind,spare),gone,_,_,rest,caps=rows[0]
    core=sorted({x%128 for x in rows[0][2]}|{0,1}|{(2<<j)+s for j in range(len(kind))for s in [0,1]})
    A={(0,1)}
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
    exceptions=[]
    for x,i in sorted(E):
        a,b=T(x),T(x^i)
        for j in range(2):par([a,b,B(j,x,i),B(j+2,x,i)],1)
        g=B(0,x,i)
        if (x,x+i) in A or (x,x+i)in gone:g=-g
        other=B(1,x,i)*(-1 if (128+x,128+x+i)in gone else 1)
        if spare:
           exceptions.append(v.id());add(-a,-b,g,other,exceptions[-1])
        else:add(-a,-b,g,other)
        add(-a,-b,-g,-other)
    le(exceptions,spare)
    for x in range(128):
        for i,k in combinations(I,2):
            if x&(i|k):continue
            P=[(x,i),(x,k),(x+i,k),(x+k,i)]
            if not all(u in E for u in P):continue
            for j in range(2):par([B(j,*u)for u in P],1)
            add(*[B(0,u,w)*(1 if (u,u+w)in A or (u,u+w)in gone else -1)for u,w in P])
    add(B(0,0,1))
    for i in [2<<j for j in range(len(kind))]:
        for x,y in [(0,i),(1,i+1),(i,i+1)]:
            add(B(0,x,x^y)*(-1 if (x,y)in gone else 1))
    for a,b in gone:add(-B(a//128,a%128,b^a))
    D={}
    true=v.id();add(true)
    # Thresholds > 1,..,> 7. Encode exact Q with weighted threshold literals.
    charges=[[]for _ in range(5)]
    for x in sorted(S):
        for j in range(4):
            idx=x.bit_count()%2+2*(j%2)
            known=128*j+x in rows[0][3]
            if known:rr=[d[128*j+x] for _,_,_,d,_,_ in rows]
            else:
                c=rest if j<2 else caps[idx]
                rr=[d for d in range(1,9)if q(d)<=c]
            l,h=min(rr),max(rr)
            u=[true]*(l-1)+[v.id()for _ in range(l,h)]+[-true]*(8-h)
            for a,b in zip(u,u[1:]):add(a,-b)
            D[j,x]=u
            if not known:
                a=[-u[0]]*4+[-u[1]]*3+[-u[2]]*2+[-u[3],u[5]]+[u[6]]*2
                charges[idx if j>=2 else 4].extend(w for w in a if w!=-true)
            f=[T(x)]+[B(j,x,i)for i in I]+[-r for r in u[l-1:h-1]]
            le(f,h);le([-a for a in f],len(f)-h)
    for r,n in zip(charges,[*caps,rest]):le(r,n)
    choices=[]
    for s,b,t,d,h,f in rows:
        assert (s,b,h,f)==((kind,spare),gone,rest,caps)
        z=v.id();choices.append(z)
        for x,a in t.items():add(-z,T(x%128) if a else -T(x%128))
        for x,a in d.items():
            for k,r in enumerate(D[x//128,x%128],1):add(-z,r if a>k else -r)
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
                for n,z in enumerate(b,1):
                    r,h=(a,z)if n>=4 else (-a,-z)
                    xs.extend([land(r,h),-land(-r,h)])
            k=60-xs.count(true);xs=[s for s in xs if abs(s)!=true]
            le(xs,k);le([-a for a in xs],len(xs)-k)
    return C,v.top
from roles import groups
if __name__=='__main__':
 start=time.process_time()
 for i,a in enumerate(groups(int(sys.argv[1]))):
    if time.process_time()-start>float(sys.argv[3]):break
    t=time.process_time()
    c,n=model(a,1)
    with Solver(name='cadical195',bootstrap_with=c)as s:
       s.conf_budget(int(sys.argv[2]))
       print(i,a[0][0],n,len(c),s.solve_limited(),s.accum_stats()['conflicts'],round(time.process_time()-t,3),flush=True)
