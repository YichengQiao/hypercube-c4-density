"""Compute the signed two-diagonal sum independently on physical graphs."""
from itertools import combinations
from pathlib import Path
import json,time
if not __debug__:raise RuntimeError("assertions required")
D=Path(__file__).resolve().parents[2]
def q(d):return (d-5)*(d-6)//2
def check(G):
    E=[0]*256
    for x,y in G:
        assert 0<=x<y<256 and (x^y).bit_count()==1 and not E[x]&(x^y)
        E[x]|=x^y;E[y]|=x^y
    d=[x.bit_count()for x in E]
    R=Z=O=C=0
    c=[0]*256
    o=[0]*256
    w=[0]*256
    r=[[0]*8 for _ in E]
    for i,j in combinations(range(8),2):
        a=1<<i;b=1<<j
        for x in range(256):
            if x&(a|b):continue
            n=sum([bool(E[x]&a),bool(E[x]&b),bool(E[x^a]&b),bool(E[x^b]&a)])
            assert n<4
            if n%2: continue
            if n==0:Z+=1
            elif bool(E[x]&a)==bool(E[x^b]&a):O+=1
            else:C+=1
            for y in (x,x^a,x^b,x^a^b):
                is_o=n==2 and bool(E[x]&a)==bool(E[x^b]&a)
                o[y]+=is_o
                if is_o:w[y]|=a|b
                c[y]+=bool(E[y]&a)!=bool(E[y]&b)
                r[y][i]+=1-2*bool(E[y]&b)
                r[y][j]+=1-2*bool(E[y]&a)
            for y in (x,x^a):
                v=y^a^b
                mismatch=((E[y]^E[v])&~(a|b)).bit_count()
                plus=bool(E[y^a]&a)!=bool(E[y^a]&b)
                if plus:assert mismatch<=min(d[y]+d[v]-2,14-d[y]-d[v])
                R+= mismatch if plus else -mismatch
    Q=sum(map(q,d));A=0;M=slack=0
    for y in range(256):
        h=sum(q(d[y]+z) for z in r[y])
        assert h>=max(0,c[y]-2*(8-d[y]))
        delta=30*h+160*q(d[y])-(20+21*(4-d[y]))*o[y]
        slack+=delta
        if (d[y],o[y],c[y],h)==(4,8,8,0):
            assert not delta and w[y]==255
            assert any((d[z],o[z],c[z],sum(q(d[z]+h0)for h0 in r[z]))!=(4,8,8,0)
                       for z in [y^(1<<k) for k in range(8)])
        else:
            assert delta>=o[y]
            M+=o[y]
        A+=h
    assert sum(c)==2*C+4*O
    assert Q==2048-3*len(G)+Z-O
    assert R==16*Z-4*O+A-8*Q
    assert R<=3*(2*C+4*O)
    assert 4*O<=17*M and M<=slack
    assert 30*(R-A)<=180*C+280*O+160*Q-slack
    return dict(edges=len(G),Q=Q,C=C,Z=Z,O=O,R=R,A=A,M=M,slack=slack,
                exceptional=(4*O-M)//8)
def main():
    start=time.process_time()
    for d in range(9):
        for c in range(d*(8-d)+1):
            a=max(0,c-2*(8-d))
            for o in range(c+1):
                p=30*a+160*q(d)-(20+21*(4-d))*o
                assert p>=o or ((d,o,c,a)==(4,8,8,0) and p==0)
    data={'empty':check([])}
    for f in ['phase74/walk/A682.edges','phase75/mixed/n5.edges','phase77/extend/paired.edges']:
        es=[tuple(map(int,l.split())) for l in (D/f).read_text().splitlines()]
        data[f]=check(es)
    data['periodic_deletion']=check([e for i,e in enumerate(es) if i%8])
    l=[1,2,4,8]
    es=[(0,i)for i in l]+[(i,i+j)for i,j in combinations(l,2)]
    es+= [(16*k,16*k+i) for j,k in enumerate(l) for i in (k,l[(j+1)%4])]
    data['exceptional_origin']=check(es)
    assert data['exceptional_origin']['exceptional']>=1
    print(json.dumps(dict(graphs=data,cpu_seconds=time.process_time()-start),indent=2))
if __name__=='__main__':main()
