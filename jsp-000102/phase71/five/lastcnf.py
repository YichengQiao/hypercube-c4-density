from data import far
source=far()
def encode(r):
    ix,h,holes,sh,joint=r[:5]
    ds=r[5:10];chosen=r[10:]
    a=source[ix]
    bs=[85-d-sum(u.bit_count()for u in a[i:20:5])for i,d in enumerate(ds)]
    assert sum(ds)==101 and sum(bs)==105
    clauses=[];n=0
    def fresh():
        nonlocal n
        n+=1;return n
    def atmost(bits,l):
        if l==0:
            clauses.extend([[-b]for b in bits]);return
        def rec(bits):
            if len(bits)==1:return bits
            u=rec(bits[:len(bits)//2]);v=rec(bits[len(bits)//2:])
            t=[fresh()for i in range(min(len(bits),l+1))]
            for s in(u,v):
                for a,b in zip(s,t):clauses.append([-a,b])
            for i,x in enumerate(u):
                for j,y in enumerate(v):
                    if i+j+1<len(t):clauses.append([-x,-y,t[i+j+1]])
            return t
        if l<len(bits):clauses.append([-rec(bits)[l]])
    def loss(a,b):
        t=fresh();clauses.extend([[-a,-b],[a,b,t]]);return t
    P,Q,R=([fresh()for x in range(64)]for i in range(3))
    AH=[fresh() for x in range(32)]
    D={};B={}
    def fix(v,b):clauses.append([v if b else -v])
    for x in range(32):
        fix(P[x+32*sh],joint>>x&1)
        if a[-3]&~a[-4]&(1<<x):fix(AH[x],False)
        if not holes>>x&1:clauses.append([-P[x],-P[x+32],-AH[x]])
        for j in range(2):
            if a[j-2]>>x&1:
                y=x+32*j
                clauses.append([-P[y],-Q[y],-R[y]])
    for i in range(5):
        slots=[(x,x+2**i) for x in range(32)if not x>>i&1]
        for z,(x,y)in enumerate(slots):
            if a[i]&a[5+i]&(1<<z):clauses.append([-AH[x],-AH[y]])
            for j in range(2):
                s=x+j*32;t=y+j*32
                d=D[s,i]=fresh();b=B[s,i]=fresh()
                if j==sh:fix(b,chosen[i]>>z&1)
                if a[5*j+i]>>z&1:clauses.append([-b,-P[s],-P[t]])
                if a[10+5*j+i]>>z&1:clauses.append([-d,-Q[s],-Q[t]])
                clauses.append([-d,-b,-R[s],-R[t]])
        for H,M,w in [(B,holes,bs),(D,h,ds)]:
            vals=[]
            for x,y in slots:
                u,v=H[x,i],H[x+32,i]
                if (M>>x|M>>y)&1:vals.extend([-u,-v])
                else:vals.append(loss(u,v))
            atmost(vals,len(vals)-w[i])
            for j in range(i):
                for x in range(64):
                    if (x>>i|x>>j)&1:continue
                    clauses.append([-H[x,i],-H[x,j],-H[x+(1<<j),i],-H[x+(1<<i),j]])
    for W,mask,t in [(R,h|holes,40),(Q,h|a[-4],39)]:
        vals=[]
        for x in range(32):
            if mask>>x&1:vals.extend([-W[x],-W[x+32]])
            else:vals.append(loss(W[x],W[x+32]))
        atmost(vals,len(vals)-t)
    atmost([-v for v in AH],20)
    atmost([-v for v in P],18)
    return n,clauses
