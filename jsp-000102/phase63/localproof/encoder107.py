"""Standard-library DIMACS encoder for the 160 physical horizontal edges.

The ordered sequential-counter clauses agree byte-for-byte with the PySAT
1.9.dev25 test, but replay and graph valuation do not need the PySAT package.
"""
import itertools

HOLES = 18575904


def build(holes=HOLES):
    edges=[(v,v+2**k) for k in range(5) for v in range(32) if not v & 2**k]
    clauses=[]; variables=160;loss=[]
    for k,(x,y) in enumerate(edges,1):
        if not (holes&(2**x|2**y)):
            variables+=1
            clauses.extend(([-k,-(k+80)],[k,k+80,variables],[-k,-variables],[-(k+80),-variables]))
            loss.append(variables)
        else:
            loss.extend((-k,-(k+80)))
    for i,j in itertools.combinations(range(5),2):
        bits=2**i+2**j
        for x in range(32):
            if x&bits:continue
            local=[e for e,(u,v) in enumerate(edges) if u&~bits==x and v&~bits==x]
            assert len(local)==4
            for off in (1,81):clauses.append([-(e+off) for e in local])
    lim=len(loss)-107; ids={}
    def var(i,k):
        nonlocal variables
        if (i,k) not in ids:
            variables+=1;ids[(i,k)]=variables
        return ids[i,k]
    for t in range(len(loss)-lim):
        clauses.append([-loss[t],var(t+1,1)])
        for j in range(1,lim+1):
            old=var(t+j,j)
            if t+1<len(loss)-lim:clauses.append([-old,var(t+j+1,j)])
            clause=[-loss[t+j],-old]
            if j<lim:clause.append(var(t+j+1,j+1))
            clauses.append(clause)
    return clauses,variables,edges,loss,ids


def extend(a,b,holes):
    clauses,n,edges,loss,ids=build(holes)
    truth={k+1:bool((a if k<80 else b) >> (k%80) & 1) for k in range(160)}
    var=160
    for k,(x,y) in enumerate(edges,1):
        if not (holes&(2**x|2**y)):
            var+=1;truth[var]=not (truth[k] or truth[k+80])
    counts=[0]
    for lit in loss:counts.append(counts[-1]+(truth[abs(lit)]==(lit>0)))
    for (i,j),v in ids.items():truth[v]=counts[i]>=j
    assert len(truth)==n
    return all(any(truth[abs(lit)]==(lit>0) for lit in row) for row in clauses)

