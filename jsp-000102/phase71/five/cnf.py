from data import far
rows=far()
def encode(r):
    f=rows[r[0]]
    b=r[1:7];c,h,k=r[7:10];ds=r[10:]
    def six(u):
        g=[0]*5
        for i in range(5):
            t=(1<<i)-1
            for z in range(32):
                if (u[i]+65536*u[5+i])>>z&1:g[i]|=1<<((z&t)+2*(z&~t))
        return g
    A=six(f[:10]);C=six(f[10:20])+[c];AC=f[-2]+(f[-1]<<32)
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
    D={}
    for x in range(64):
        if AC>>x&1:clauses.append([-P[x],-Q[x],-R[x]])
    for i in range(5):
        sep=[]
        for x in range(64):
            if x>>i&1:continue
            y=x^(1<<i)
            g=D[x,i]=fresh()
            if b[i]>>x&1:clauses.append([-g,-R[x],-R[y]])
            if C[i]>>x&1:clauses.append([-g,-Q[x],-Q[y]])
            if A[i]&b[i]&(1<<x):clauses.append([-P[x],-P[y]])
            if x<32:continue
            if A[i]&(A[i]>>32)&(1<<(x-32)):clauses.append([-AH[x-32],-AH[y-32]])
            d=D[x-32,i]
            if h&((1<<(x-32))|(1<<(y-32))):sep.extend([-g,-d])
            else:sep.append(loss(g,d))
        atmost(sep,len(sep)-ds[i])
        for j in range(i):
            for x in range(64):
                if x&((1<<i)|(1<<j)):continue
                clauses.append([-D[x,i],-D[x,j],-D[x+(1<<j),i],-D[x+(1<<i),j]])
    def join(J,t,mask):
        sep=[]
        for x in range(32):
            if mask>>x&1:sep.append(loss(J[x],J[x+32]))
            else:sep.extend([-J[x],-J[x+32]])
        atmost(sep,len(sep)-t)
    join(Q,64-k,c&~h)
    join(R,85-AC.bit_count(),b[5]&~h)
    for x in range(32):
        if b[5]>>x&1:clauses.append([-P[x],-P[x+32],-AH[x]])
        if f[-3]&c&(1<<x):clauses.append([-AH[x]])
    atmost([-x for x in AH],20)
    atmost([-x for x in P+Q],43)
    return n,clauses
