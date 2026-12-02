"""Independent standard-library physical CNF for two five-cube layers and a target edge count."""
from itertools import combinations
from hashlib import sha256
def formula(m,k):
    edges=[(x,x|1<<i) for x in range(32) for i in range(5) if not x>>i&1]
    ids={e:i+1 for i,e in enumerate(edges)};rows=[];loss=[];n=160
    for j,(x,y) in enumerate(edges,1):
        if (m>>x|m>>y)&1:loss.extend((-j,-(80+j)))
        else:
            n+=1;rows.extend([[-j,-(80+j)],[j,80+j,n],[-j,-n],[-(80+j),-n]])
            loss.append(n)
    for i,j in combinations(range(5),2):
        a,b=1<<i,1<<j
        for x in range(32):
            if x&(a|b):continue
            q=[ids[e] for e in [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)]]
            for off in (0,80):rows.append([-(v+off) for v in q])
    # Sequential upper bound on the number of physical slots lost from maximal occupancy.
    limit=len(loss)-k
    if limit<0:rows.append([])
    elif limit==0:rows.extend([[-l] for l in loss])
    else:
        z={}
        def gate(i,h):
            nonlocal n
            if (i,h) not in z:n+=1;z[i,h]=n
            return z[i,h]
        for t in range(k):
            rows.append([-loss[t],gate(t+1,1)])
            for h in range(1,limit+1):
                v=gate(t+h,h)
                if t+1<k:rows.append([-v,gate(t+h+1,h)])
                clause=[-loss[t+h],-v]
                if h<limit:clause.append(gate(t+h+1,h+1))
                rows.append(clause)
    return n,rows,edges
def dimacs(n,rows):
    return (f'p cnf {n} {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows)).encode()
def check(g,m,k):
    physical=[(x,x|1<<i) for x in range(32) for i in range(5) if not x>>i&1]
    G=[{e for j,e in enumerate(physical) if (mask>>j)&1} for mask in g]
    assert len(G[0])+len(G[1])>=k and all(not {(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)}<=S
        for S in G for a,b in combinations([1,2,4,8,16],2) for x in range(32) if not x&(a|b))
    assert all((m>>x|m>>y)&1 for x,y in G[0]&G[1])
