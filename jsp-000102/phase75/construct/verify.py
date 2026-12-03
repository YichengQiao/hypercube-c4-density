"""Physical checks of the involution, folding identity and signed triple prices."""
from itertools import combinations
from pathlib import Path
from cells import census
import hashlib,json,random,sys,time
D=Path(__file__).resolve().parent
def edge(x,y):return min(x,y),max(x,y)
def cube():
    planes=[]
    for i,j in combinations(range(8),2):
        a,b=1<<i,1<<j
        for x in range(256):
            if x&(a|b):continue
            v=[x,x|a,x|a|b,x|b]
            planes.append((a|b,v,[edge(v[k],v[(k+1)%4]) for k in range(4)]))
    return planes
PLANES=cube()
ALL=[(x,x+(1<<d))for x in range(256)for d in range(8)if not x>>d&1]
def masks(g):
    v=[0]*256
    for x,y in g:
        d=x^y
        assert 0<=x<y<256 and d.bit_count()==1 and not v[x]&d
        v[x]|=d;v[y]|=d
    return v
def fold(g,i):
    t=masks(g)
    return g^{(x,y)for x,y in ALL if x^y!=i and (t[x]^t[y])&i==0}
def charge(g):
    return sum((t.bit_count()-5)*(t.bit_count()-6)//2 for t in masks(g))
def shape(p):
    k=sum(p)
    if k==0:return 'Z'
    if k==2:return 'O'if p[0]==p[2]else 'Y'
    if k==4:return 'F'
    return 'odd'
def statuses(g):
    return [[e in g for e in fs]for _,_,fs in PLANES]
def run(g):
    T=3*len(g)-2048
    q=charge(g);allv=masks(g)
    src=statuses(g);typ=list(map(shape,src))
    Z,O,Y,F=[typ.count(c)for c in 'ZOYF']
    assert q==Z-O+F-T
    items=[]
    deltas=[[[]for _ in range(256)]for __ in range(8)]
    degree=[a.bit_count()for a in allv]
    price=biased=first=0
    for (ij,vs,_),p,k in zip(PLANES,src,typ):
        if k=='odd':continue
        for j in range(8):
            if ij>>j&1:
                for x in vs:deltas[j][x].append(1-2*bool(allv[x]&(ij^(1<<j))))
        a,b,c,d=[degree[x]for x in vs]
        w=a+b+c+d-20
        if k=='Z':price-=2*w+abs(a-c)+abs(b-d);first+=2*w
        if k=='O':price-=w;first+=4
        if k=='F':first+=2*(4-w)
        if k=='Y':
            u=next(l for l in range(4)if p[l-1] and p[l])
            a,b,c,d=[degree[vs[(l+u)%4]]for l in range(4)]
            price+=10+a-3*c-abs(b-d);first+=4+2*(c-a)
            biased+=(a==6 and c==5)
    cross=sum(a*b for v in deltas for u in v for a,b in combinations(u,2))
    if not F:
        assert price>=8*T+8*q+8*Z+cross
        if q==0:assert biased>=price
    for c in range(8):
        i=1<<c;j=fold(g,i);assert fold(j,i)==g
        assert all(a&i==b&i for a,b in zip(allv,masks(j)))
        changed=statuses(j);v=[n for n,(d,*_)in enumerate(PLANES)if d&i]
        h=[n for n,(d,*_)in enumerate(PLANES)if not d&i]
        def side(ns,k):return sum(typ[n]==k for n in ns)
        z,o,f=[side(v,s) for s in 'ZOF']
        ot=sum(typ[n]=='O'and bool(allv[PLANES[n][1][0]]&i)for n in v)
        ou=o-ot
        assert len(j)-len(g)==2*(z+ot-ou-f)
        assert all(sum(a)%2==sum(b)%2 for a,b in zip(src,changed))
        qp=charge(j)
        md=masks(j)
        assert all(degree[x]+sum(deltas[c][x])==md[x^i].bit_count() for x in range(256))
        diagonal=0
        for n in h:
            if typ[n]=='odd':continue
            _,vs,_=PLANES[n];p=src[n]
            for k in (0,1):
                if (allv[vs[k]]^allv[vs[k+2]])&i:
                    diagonal+=1 if p[k]==p[k+1]else -1
        hp=sum({'O':2,'Y':1}.get(shape(changed[n]),0)for n in h)
        assert hp==diagonal+2*(O-o)+side(h,'Y')
        assert qp+hp+8*T+7*q+12*ot+6*(O-o)==8*(Z-z)+side(h,'Y')+12*f+8*(F-f)
        if F==0 and sum(side(h,k)for k in 'ZY')==0:assert len(g)<=682
        items.append([len(j),qp,hp,diagonal])
    _,cost,loss,signed=map(sum,zip(*items))
    assert cost==8*q+cross+first
    assert cost+loss==6*Y-8*T-8*(Z-O)+16*F
    assert cost+signed==-8*T-8*Z-4*O+16*F
    # Upper price for every negative diagonal, plus a lower price for positive ones.
    bound=0
    for (ij,v,_),p,k in zip(PLANES,src,typ):
        if k=='odd':continue
        for t in (0,1):
            a,b=(allv[v[z]]&~ij for z in (t,t+2))
            u,w=a.bit_count(),b.bit_count()
            if p[t]==p[t+1]:bound-=abs(u-w)
            else:bound+=min(u+w,12-u-w)
    assert bound>=-signed
    return dict(edges=len(g),Q=q,Z=Z,O=O,Y=Y,F=F,folded=items,diagonal_upper=bound,cross=cross,price=price if not F else None,biased=biased)
def main():
    now=time.process_time()
    assert len(PLANES)==1792 and len(ALL)==1024
    raw=json.loads((D.parents[2]/'verification/q8_odd_square_682.json').read_text())['edges']
    odd=set(map(tuple,raw))
    g={tuple(map(int,s.split()))for s in (D.parents[1]/'phase64/layers/control.edges').read_text().splitlines()}
    assert len(g)==len(odd)==682
    sets={'odd':odd,'nonodd':g,'invalid683':g|{next(e for e in ALL if e not in g)},'empty':set(),'full':set(ALL)}
    rng=random.Random(75)
    for i in (128,511,683):sets[str(i)]=set(rng.sample(ALL,i))
    rows={name:run(v)for name,v in sets.items()}
    assert rows['odd']['F']==rows['nonodd']['F']==0 and rows['invalid683']['F']>0
    cnt=census()
    obj=dict(rows=rows,Q3_scores=[[*k,v]for k,v in sorted(cnt.items())])
    f=D/'verify.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=obj,cpu_s=time.process_time()-now),indent=2)+'\n')
    assert json.loads(f.read_text())['checked']==obj
    print(len(rows)*8,'axial folds,',sum(cnt.values()),'legal three-cubes.')
if __name__=='__main__':main()


