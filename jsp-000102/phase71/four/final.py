from scan71 import *
import itertools
from pysat.card import IDPool,CardEnc
def convert(R,B,hc,t,sw,z):
    perm=list(itertools.permutations(range(5)))[t//32];f=lambda x:(t%32)^sum((x>>j&1)<<perm[j]for j in range(5))
    word=lambda w:sum(1<<f(x)for x in range(32)if w>>x&1)
    ac=[]
    for j in range(4):
        y=[0]*5
        for d in range(5):
            p=perm[d]
            for ix,x in enumerate(x for x in range(32)if not x>>d&1):
                if R[(j^sw)*5+d]>>ix&1:
                    u=f(x);o=(u%(1<<p))+((u>>(p+1))<<p);y[p]|=1<<o
        ac.append(y)
    _,hd,hb,*r=B;b=[r[5:10],r[10:15]]
    req=[r[j]-sum(g[j].bit_count()for g in b)for j in range(5)]
    assert [85-sum(g[i].bit_count()for g in ac)for i in range(5)]==r[:5]
    return [hd,hb,word(hc),req,b,ac,z,[word(R[22+(i^sw)])for i in range(2)]]
def formula(q):
    hd,hb,hc,req,b,ac,z,joins=q;cl=[];n=IDPool()
    add=cl.append
    card=lambda a,k:cl.extend(CardEnc.atmost(a,k,vpool=n).clauses)
    E={(d,x):[n.id(),n.id()]for d in range(5)for x in range(32)if not x>>d&1}
    J=[[[n.id(),n.id()]for x in range(32)]for _ in range(2)]
    def losses(vals,f):
        a,b=vals
        if not f:return [-a,-b]
        v=n.id();add([-a,-b]);add([a,b,v]);return [v]
    for d in range(5):
        ls=[]
        for i,x in enumerate(v for v in range(32)if not v>>d&1):
            y=x+2**d
            ls+=losses(E[d,x],not(hd>>x&1 or hd>>y&1))
            for r,arm in enumerate([b,ac[2:]]):
                for k in [0,1]:
                    if arm[k][d]>>i&1:add([-E[d,x][k],-J[r][x][k],-J[r][y][k]])
            for j in range(d):
                if x>>j&1:continue
                for k in (0,1):add([-E[l,w][k]for l,w in ((d,x),(d,x+2**j),(j,x),(j,y))])
        card(ls,len(ls)-req[d])
    for r,u in enumerate([hb,hc]):
        bound=40 if r==0 else 246+z-sum(req)-sum(x.bit_count()for a in ac[2:]for x in a)
        ls=[]
        for x in range(32):ls+=losses(J[r][x],not((hd|u)>>x&1))
        card(ls,len(ls)-bound)
    U=[[n.id(),n.id()]for _ in range(32)]
    card([-v for ls in U for v in ls],64-(264-z-sum(x.bit_count()for a in ac[:2]+b for x in a)))
    for j in range(2):
        for d in range(5):
            for i,x in enumerate(v for v in range(32)if not v>>d&1):
                if ac[j][d]&b[j][d]&(1<<i):add([-U[x][j],-U[x+2**d][j]])
        for i in range(32):
            if joins[j]>>i&1:add([-U[i][j],-J[0][i][j],-J[1][i][j]])
    return n.top,cl
def terms(minor,pos,positive,B):
    far=read(J/'phase70/adj/far4.json.gz')['checked']['rows']
    for i,j,t,swap,hc in sorted({tuple(r[:5])for r in minor}):
        yield [i,j,t,swap,hc],convert(far[i],B[j],hc,t,swap,2)
    for r,j,t,swap in pos:
        i,*rest=positive[r];hc=rest[24]
        for z in (1,2):
            q=convert(rest[:24],B[j],hc,t,swap,z)
            yield ['+',r,j,t,swap,hc,z],q

