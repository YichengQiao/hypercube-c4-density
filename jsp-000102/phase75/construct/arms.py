from itertools import product
R=[(0,1),(0,2),(2,3),(1,3)]
def setup(b):
    A=(1,1,0,1);B=(1,0,b,b);T=(1,1,1,0)
    base=[0]*16
    for i,(x,y)in enumerate(R):
        for z in (x,y):
            base[z]+=A[i];base[z+4]+=B[i]
            base[z+8]+=A[i]^(T[x]==T[y]);base[z+12]+=B[i]^(T[x]==T[y])
    for j in range(16):base[j]+=T[j%4]
    choices=[]
    for X,Y,V in product(list(product([0,1],repeat=4)),repeat=3):
        if X[2]+X[3]!=1:continue
        if any(T[j]*V[j] and X[j]==Y[j]for j in range(4)):continue
        if any(V[x]*V[y] and (X[x]^X[y]^A[i])==(Y[x]^Y[y]^B[i])for i,(x,y)in enumerate(R)):continue
        z=list(X)+list(Y)+[X[i]^(V[i]==T[i])for i in range(4)]+[Y[i]^(V[i]==T[i])for i in range(4)]
        choices.append(z)
    lo=[6,6,4,4,6,6,6,5,5,5,5,5,5,5,5,5]
    hi=lo.copy();hi[7]=hi[11]=hi[15]=6
    return choices,[a-b for a,b in zip(lo,base)],[a-b for a,b in zip(hi,base)]
def run(b):
    s,lo,hi=setup(b)
    project=lambda z:tuple(z[k] for k in (2,3,6,7,10,11,14,15))
    table=set()
    for X,B,C,u,v in product((0,1),repeat=5):
        if u and B==X:continue
        if u and v and B^C^b:continue
        table.add((X,1-X,B,C,X^u,(1-X)^(1-v),B^u,C^(1-v)))
    assert table==set(map(project,s))
    L,U=map(project,(lo,hi))
    w=((0,-1,0,1,0,1,0,1),(0,0,1,1,1,1,-1,1))[b]
    mn=sum(t*(a if t>0 else c)for a,c,t in zip(L,U,w))
    mx=max(sum(x*t for x,t in zip(row,w))for row in table)
    assert mn==11+5*b and mx==2+b and 5*mx<mn
    # Independent DP over five actual sets of possibilities.
    dp={(0,)*8};counts=[]
    for i in range(1,6):
        cand={tuple(x+y for x,y in zip(a,b))for a in dp for b in table}
        dp={r for r in cand if all(l-(5-i)<=x<=u for x,l,u in zip(r,L,U))}
        counts.append(len(dp))
    assert not dp
    return dict(full_four_site=len(s),two_site=len(table),minimum=mn,maximum=mx,dp=counts)
if __name__=='__main__':
    import sys,time,json
    from pathlib import Path
    now=time.process_time()
    rows=[run(i)for i in (0,1)]
    f=Path(__file__).with_suffix('.json')
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=rows,cpu_s=time.process_time()-now),indent=2)+'\n')
    assert json.loads(f.read_text())['checked']==rows
    print(rows)
