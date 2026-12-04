import sys
from pathlib import Path
DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR.parents[1]/'phase88/zero'))
from model import *
HERE=DIR
def model(name):
    L,l,r,t,mode=map(int,name[:5])
    pay=int(name[5]) if len(name)>5 else 6
    h=source;a=addition;m=deletion
    cs=[[1],[m(0)]]
    fixed=set()
    for j in range(1,5):
        z=[edge(0,j),edge(1,j),edge(1<<j,0)]
        add=z if j>4-t else [z[0 if j<=l else 1 if j<=l+r else 2]]
        fixed.update(add)
        cs.extend([a(e) if e in add else h(e)] for e in z)
    nv=3584
    def new():
        nonlocal nv
        nv+=1;return nv
    def cap(xs,k):
        # unary carry
        prev=[]
        for x in xs:
            nxt=[new() for _ in range(min(k,len(prev)+1))]
            cs.append([-x,nxt[0]])
            for j,z in enumerate(prev):
                cs.extend(([-z,nxt[j]],[-x,-z]+nxt[j+1:j+2]))
            prev=nxt
    high,low,seven,fee=[[new() for _ in STARS] for _ in range(4)]
    cost=[new() for _ in SQ]
    u=[new() for _ in EDGES]
    for e,(x,y) in enumerate(EDGES):
        ref=(x&((x^y)-1)).bit_count()%2
        for b,c in product(range(2),repeat=2):
            cs.append([(-1 if b else 1)*(x+1),(-1 if c else 1)*(y+1),(1 if b^c^ref else -1)*h(e)])
        cs.extend(([-m(e),h(e)],[-a(e),-h(e)],[-a(e),u[e]],[-h(e),u[e]],[-u[e],h(e),a(e)]))
    for x,es in enumerate(STARS):
        # 4 .. 7 and 4/7 exceptional. 
        cs.extend(list(s) for s in combinations(map(h,es),5))
        cs.append([-u[e] for e in es])
        for n,b in ((5,-low[x]),(6,high[x]),(7,seven[x])):
            cs.extend([b,*s] for s in combinations([-h(e)for e in es],n))
            cs.extend([-b,*s] for s in combinations(map(h,es),9-n))
        cs.extend([fee[x],*s]for s in combinations([-u[e]for e in es],7))
        cs.append([fee[x],-low[x],*map(a,es)])
        for e in es:cs.append([-high[x],-a(e),fee[x]])
        # Charge at most one neighbor after flipping a degree-four vertex.
        bad=[]
        for e in es:
            y=sum(EDGES[e])-x
            b=new();bad.append(b)
            cs.extend(([-low[x],-h(e),high[y],b],[-low[x],h(e),-high[y],b],
                       [-low[x],-h(e),-low[y]],[-low[x],h(e),-seven[y]]))
        cs.extend([-i,-j]for i,j in combinations(bad,2))
    for s in range(2):
        cap([b[x]for x in range(256)if x.bit_count()%2==s for b in (low,seven)],1)
    cap(fee+cost,L)
    if mode==0:
        cap([m(e)for e in range(1,1024)],pay)
        for e in range(1024):
            if e not in fixed:cs.append([-a(e)])
        # union fee for lower charge may disappear with another addition.
        cs=[row for row in cs if not (len(row)==10 and row[0] in fee)]
    else:
        nv=exact_count(cs,[m(e)for e in range(1,1024)],6,nv)
        nv=exact_count(cs,[a(e)for e in range(1024)if e not in fixed],8-len(fixed),nv)
    private=[[]for e in EDGES]
    for F,c in zip(SQ,cost):
        cs.append([-u[e] for e in F]+list(map(m,F)))
        for i,j in combinations(F,2):
            cs.append([-a(i),-a(j),c])
            if mode:
                cs.append([-m(i),-m(j),c]+[a(e)for e in F if e not in (i,j)])
        for e in F:
            arms=F[2:] if e in F[:2]else F[:2]
            cs.append([-a(e),c,*map(h,arms)])
            if mode:
                oth=[f for f in F if f!=e]
                cs.append([c,*[-m(f)for f in oth]])
                b=new();private[e].append(b)
                cs.append([-b,m(e)])
                for f in oth:cs.extend(([-b,-m(f)],[-b,u[f]]))
                for f in oth:
                    cs.extend([-a(e),-m(f),c,h(k)]for k in oth if k!=f)
    if mode:
        for e,vs in enumerate(private):
            for k in range(7):cs.append([-m(e),*vs[:k],*vs[k+1:]])
    return cs
