"""Verify the LP rows by comparing multilinear Boolean polynomials, then audit both trees."""
from charge import *
import gzip,json,math
from collections import defaultdict
def verify(score,goal):
    u,rs=formula(score,0);diag=256;idx=0
    for side in [0,1]:
        X={v for v in range(128)if v.bit_count()%2==side}
        # Twice the charge of every vertex as a polynomial in the 128 marks.
        poly={}
        for y in sorted(set(range(128))-X):
            e={x: 2*int(tuple(sorted([x,y])) in H)-1 for x in X if (x^y).bit_count()==1}
            assert len(e)==7
            e[y]=3;v=2-sum(p==1 for p in e.values())
            # Folded charge = (e*t+v)(e*t+v-1)/2.
            # Check the range used for its column bound even for unphysical masks.
            for m in range(v+sum(min(0,p)for p in e.values()),v+sum(max(0,p)for p in e.values())+1):
                assert 0<=m*(m-1)//2<=u[128+y]
                assert all(a*m-a*(a+1)//2<=m*(m-1)//2 for a in range(-3,4))
            c=defaultdict(int);c[()]=v*(v-1)
            for i,z in e.items():
                c[i,]+=(2*v-1)*z
                for j,f in e.items():c[tuple(sorted({i,j}))]+=z*f
            poly[y+128]=c
            for a in [-3,-2,-1,1,2,3]:
                rr={j:w*a for j,w in e.items()};rr[y+128]=-1
                assert rs[idx]==(rr,a*(a+1)//2-a*v);idx+=1
        while max(rs[idx][0])>=256 and len(rs[idx][0])==3:
            rr,_=rs[idx];assert diag==max(rr) and u[diag]==1
            a,b=sorted(set(rr)-{diag})
            assert a<b<128
            poly[diag]={(a,):2,(b,):2,(a,b):-4}
            for i in (0,1):
                for j in (0,1):
                    for r,h in rs[idx:idx+2]:
                        assert sum(({a:i,b:j,diag:i^j}[k])*p for k,p in r.items())<=h
            idx+=2;diag+=1
        obj,b=rs[idx];idx+=1
        c=defaultdict(int);c[()]=-2*b
        for i,p in obj.items():
            if i<128:c[i,]+=2*p
            else:
                for key,z in poly[i].items():c[key]+=p*z
        # 2(objective - RHS) = 6(threshold - score(X)).
        c[()]-=6*(score-4*len(H))
        for i in range(128):c[i,]+=12
        for i in range(128):
            for j in range(i):
                if (i^j).bit_count()==1:c[j,i]+=(-6 if(j,i)in H else 6)
        assert not any(c.values())
    assert u[:128]==[1]*128 and len(u)==diag and len(rs)==idx
    c=json.loads(gzip.decompress((D/f'm{score}-{goal}.json.gz').read_bytes()))
    assert (c['score'],c['goal'])==(score,goal)
    for W,V in c.get('pool',[]):
        assert goal==683
        balance=defaultdict(int);coef=[-120]*128
        rhs=120*(len(H)+448-goal)
        for i,p in W:
            assert type(p)==int and p>0
            f=ss[i];zz=Counter(y for e in f for y in e)
            assert len(set(f))==len(zz)==4 and set(zz.values())=={2} and all(e in es for e in f)
            for e in f:balance[e]+=p
            rhs-=p
        for i,j,p in V:
            assert (i,j) in H and type(p)==int and p>0
            coef[i]+=p;coef[j]+=p;rhs+=p;balance[i,j]+=p
        rhs+=sum(a-120 for a in balance.values()if a>120)
        g=max(1,math.gcd(*coef));rs.append(({i:z//g for i,z in enumerate(coef)if z},rhs//g))
    stack=[(c['tree'],{})];count=0
    while stack:
        t,fix=stack.pop();count+=1
        if len(t)!=1:
            j,left,right=t;assert type(j)==int and j not in fix and 0<=j<128
            stack.extend([(left,{**fix,j:0}),(right,{**fix,j:1})]);continue
        bal=defaultdict(int);hi=0
        for i,w in t[0]:
            assert type(w)==int and w>=0
            p,b=rs[i];hi+=w*b
            for x,k in p.items():bal[x]-=k*w
        for x,k in bal.items():hi+=k*fix[x] if x in fix else max(0,k*u[x])
        assert hi<0
    assert count==c['n']
    print(score,goal,count)
if __name__=='__main__':
    verify(1367,0)
    if '--first' not in sys.argv:verify(1366,683)
