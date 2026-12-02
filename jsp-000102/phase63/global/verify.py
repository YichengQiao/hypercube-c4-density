"""Physical faces, ordered profiles, the four triple geometries, and the exceptional four-star."""
from pathlib import Path
from itertools import combinations
from math import comb
from collections import Counter
import json,hashlib,argparse,sys,time
HERE=Path(__file__).resolve().parent
PRICE=[678,480,282,144,54,0,0,90,354]
GEOM=[(m,i) for a,b in combinations(range(8),2) for m in [(1<<a)|(1<<b)] for i in range(256) if not i&~m]
def fullcells(xs):
    return {n for n,(q,s) in enumerate(GEOM) if sum((x&q)==s for x in xs)%2}
def angles(T):
    a,b,c=T
    return tuple(sorted(((a^b).bit_count(),(a^c).bit_count(),(b^c).bit_count())))
def geometry():
    # Every triple can be translated so its first word is zero. Use distance only in the alternative check.
    geom={};pairs=Counter()
    allowed=[i for i in range(1,256) if i.bit_count() in (4,6,8)]
    for a,b in combinations(allowed,2):
        if (a^b).bit_count() not in (4,6,8):continue
        tri=(0,a,b);D=angles(tri);geom.setdefault(D,(tri,len(fullcells(tri))));pairs[D]+=1
        colors=Counter(((a>>k&1),(b>>k&1)) for k in range(8));ns=[colors[1,0],colors[1,1],colors[0,1]]
        val=28+2*sum(x*y for x,y in combinations(ns,2))
        # Independently compare all 28 direction-pairs and their coordinate signatures.
        odd=sum(sum(v%2 for v in Counter(i&mask for i in tri).values())
                 for mask in dict.fromkeys(m for m,_ in GEOM))
        assert val==odd==geom[D][1]
    return [[list(d),list(tr),o,pairs[d]] for d,(tr,o) in sorted(geom.items())]
def physical(E):
    arms=[0]*256
    for a,b in E:
        assert a!=b and (a^b).bit_count()==1 and not arms[a]&(a^b)
        arms[a]|=a^b;arms[b]|=a^b
    squares=0
    for q,_ in GEOM[::4]:
        i=q&-q;j=q^i
        for v in range(256):
            if not v&q:squares+=int(arms[v]&q==q and arms[v^i]&j!=0 and arms[v^j]&i!=0)
    if squares:return [len(E),squares]
    check=[]
    for parity in range(2):
        vertices=[x for x in range(256) if x.bit_count()%2==parity]
        degrees=Counter(arms[x].bit_count() for x in vertices)
        T=[x for x in vertices if arms[x]==255];odd=0
        sums=[0]*4
        for q,b in GEOM:
            roots=[x for x in vertices if x&q==b];d=[(arms[x]&~q).bit_count() for x in roots]
            s=sum(comb(k,3) for k in d);l=sum(k<=2 for k in d);c=d.count(6);k=sum(arms[x]==255 for x in roots)
            assert (s+l-32-c)%3==0 and 4*s+2*c<=632+5*l
            assert 2*s+c+3*(c%2)<=316+4*l
            assert 2*s+3*(k%2)+3*k<=316+4*l+2*c
            if l<=1:
                v=316+4*l-2*s-c-3*(c%2)-6*(l==1 and c%2==0)
                assert v>=0 and v%6==0
            odd+=k%2;sums=[a+b for a,b in zip(sums,(s,l,c,k))]
        assert odd==len(fullcells(T))
        w=sum(PRICE[d]*a for d,a in degrees.items())+3*odd
        assert w<=136512-198*len(E)
        assert w-3*odd==2*sums[0]-4*sums[1]-2*sums[2]+3*sums[3]-198*len(E)+790*128
        check.append([len(T),odd,w])
    return [len(E),squares,check]
def lower_stars():
    T=(0,15,51);old=fullcells(T);counts=Counter()
    for x in range(256):
        if x.bit_count()%2 or x in T:continue
        for S in combinations(range(8),4):
            M=sum(1<<k for k in S)
            if any((x^y).bit_count()==2 and ((x^y)&M)==(x^y) for y in T):continue
            odd=len({j for j,(q,k) in enumerate(GEOM) if (q&M)==q and x&q==k}&old)
            counts[odd]+=1
    return sorted(counts.items())
def profiles():
    sys.path.insert(0,str(HERE.parents[1]/'phase62/global'))
    from shore import baseline
    import numpy as np
    N,B,_,_=baseline();N=np.asarray(N);h=N[:,8];price=N@PRICE
    for t in range(9):
        L=N@[max(t-d,0) for d in range(9)];ok=(8*t-36)*h[:,None]<=L[None,:]
        B&=ok&ok.T
    old=B.copy();allowed=np.array([0,28,44,52,0,0,0]);keep=price+3*allowed[h]<=1278
    B&=keep[:,None]&keep[None,:]
    rows=[]
    for v in range(4):
        m=h[:,None]+h[None,:]==v;rows.append([v,int((old&m).sum()),int((B&m).sum())])
    marked=[(n,o,int((B&((h==n)&(price+3*o<=1278))[:,None]).sum())) for n,opts in
            [(2,[44,54,56]),(3,[52,58,60,68])] for o in opts]
    return dict(rows=rows,marked=marked,sha256=hashlib.sha256(np.packbits(B.ravel(),bitorder='little').tobytes()).hexdigest())
def main():
    geom=geometry();ex=lower_stars();pars=profiles()
    assert [(r[0],r[2]) for r in geom]==[([4,4,4],52),([4,4,6],58),([4,4,8],60),([4,6,6],68)]
    assert sum(n for _,n in ex)==7508 and sum(n for i,n in ex if i>=5)==735
    source=HERE.parents[2]/'verification/q8_odd_square_682.json'
    checks=[physical([(v,v^(1<<i)) for v in tr for i in range(8)]) for _,tr,_,_ in geom]
    return dict(angles=geom,four_star=ex,profiles=pars,controls=checks,
        witness_hash=hashlib.sha256(source.read_bytes()).hexdigest(),witness682=physical(json.loads(source.read_bytes())['edges']),
        failure=physical([(0,1),(0,2),(2,3),(1,3)]))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    s=time.process_time();data=json.loads(json.dumps(main()));t=round(time.process_time()-s,3);f=HERE/'checked.json'
    if args.record:f.write_text(json.dumps(dict(checked=data,cpu=t),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==data
    print(data['profiles'],t)
