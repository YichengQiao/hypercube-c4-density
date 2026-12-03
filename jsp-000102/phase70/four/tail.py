from quotient import objectof
from itertools import combinations
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
def model(row,one=False):
    holes,col,arms=objectof(row)
    assert sorted(col)==[18,20,20,20,20]
    n=IDPool();C=[]
    add=C.append
    def card(lits,bound):
        C.extend(CardEnc.atmost(lits,bound,vpool=n,encoding=EncType.seqcounter).clauses)
    def cover(values):
        v=n.id()
        for term in values:add([-x for x in term]+[v])
        return v
    E={(d,x):[n.id(),n.id()] for d in range(5)for x in range(32)if not x>>d&1}
    H=[n.id()for _ in range(32)]
    joins=[[n.id()for _ in range(4)] for x in range(32)]
    card(H,4);card([-a for a in H],28)
    for d in range(5):
        cap=20-col[d];cost=[]
        for i,x in enumerate(v for v in range(32)if not v>>d&1):
            y=x+2**d
            u,v=E[d,x];a,b=H[x],H[y]
            add([-u,-v,a,b])
            # slot cost 1+a+b-u-v
            terms=[a,b,-u,-v]
            for k in range(1,4):
                if k>cap:
                    for s in combinations(terms,k+1):add([-w for w in s])
                    break
                cost.append(cover(list(combinations(terms,k+1))))
            for j,layer in enumerate(arms):
                if layer[d]>>i&1:add([-joins[x][j],-joins[y][j],-E[d,x][j%2]])
            for d2 in range(d):
                if x>>d2&1:continue
                for z in (0,1):add([-E[b,t][z]for b,t in [(d,x),(d,x+2**d2),(d2,x),(d2,y)]])
        if cap:card(cost,cap)
    # For each join to 8-hole room, total cost <= 4
    for j,h in enumerate(holes[:1] if one else holes):
        cost=[]
        for x in range(32):
            a,b=joins[x][2*j:2*j+2]
            if h>>x&1:cost.extend([-a,-b,H[x]])
            else:
                add([-a,-b,H[x]])
                cost.extend([cover(list(combinations([-a,-b,H[x]],k))) for k in (2,3)])
        card(cost,4)
    return n.top,C

