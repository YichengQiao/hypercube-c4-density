# Adapted from phases 34/optimal-source and 36/exchange.
from pathlib import Path
from itertools import combinations,product
import hashlib
HERE=Path(__file__).resolve().parent; JSP=HERE.parents[1]
AX=range(8)
EDGES=[(v,v^(1<<i)) for v in range(256) for i in AX if not v>>i&1]
IDX={e:j for j,e in enumerate(EDGES)}
def edge(v,j):return IDX[tuple(sorted((v,v^(1<<j))))]
SQ=[(edge(v,i),edge(v^1<<j,i),edge(v,j),edge(v^1<<i,j)) for v in range(256) for i,j in combinations(AX,2) if not v&(1<<i|1<<j)]
STARS=[[edge(v,i) for i in AX] for v in range(256)]
INC=[[g for g in SQ if e in g] for e in range(1024)]

def board(parallel,radius):
    selected=[edge(1<<j,0) for j in range(1,parallel+1)]
    if parallel<4:selected.append(edge(0,parallel+1))
    if parallel==2:selected.append(edge(1,4))
    m=edge(0,0)
    positive={m}
    for e in selected:
        sq=[s for s in INC[e] if m in s];assert len(sq)==1;positive.update(set(sq[0])-{e})
    ends={v for e in selected for v in EDGES[e]}
    watch=ends|{0,1}
    for _ in range(radius):watch|={x^1<<j for x in watch for j in range(8)}
    lit=lambda e:257+e
    clauses=[[1]]+[[lit(e)] for e in sorted(positive)]+[[-lit(e)] for e in selected]
    edges=set(positive)|set(selected)|{e for v in watch for e in STARS[v]}
    for e in selected:
        x,y=EDGES[e];d=(x^y).bit_length()-1
        for j in range(8):
            if j==d:continue
            l,r=edge(x,j),edge(y,j);edges.update((l,r));clauses.append([lit(l),lit(r)])
    for e in sorted(edges):
        x,y=EDGES[e];ref=(x&((x^y)-1)).bit_count()%2
        for a,b in product(range(2),repeat=2):
            clauses.append([(-1 if a else 1)*(x+1),(-1 if b else 1)*(y+1),(1 if a^b^ref else -1)*lit(e)])
    for v in sorted(watch):
        inc=[lit(e) for e in STARS[v]]
        clauses += [list(s) for s in combinations(inc,5)]
        clauses += [[1281+v,*s] for s in combinations(inc,4)]
        clauses += [[-e for e in s] for s in combinations(inc,6 if v in ends else 7)]
    for x,y in combinations(sorted(watch),2):
        if (x^y).bit_count()%2==0:clauses.append([-(1281+x),-(1281+y)])
    return clauses,watch,selected,positive

def exact_count(cs,lits,k,nv):
    # p_j is true precisely when the prefix weight is at least j.
    true=nv+1;nv=true;cs.append([true]);prev=[true]+[-true]*(k+1)
    for bit in lits:
        nxt=[true]
        for j in range(1,k+2):
            nv+=1;z=nv;a=prev[j];b=prev[j-1]
            cs.extend(([-a,z],[-b,-bit,z],[-z,a,b],[-z,a,bit]))
            nxt.append(z)
        prev=nxt
    cs.extend(([prev[k]],[-prev[k+1]]));return nv

def source(e):
    return e + 257

def addition(e):
    return e + 1537

def deletion(e):
    return e + 2561

def dimacs(cs):
    n = max(abs(v) for c in cs for v in c)
    return (f'p cnf {n} {len(cs)}\n' + ''.join(' '.join(map(str,c))+' 0\n' for c in cs)).encode('ascii')

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def make(p):
    clauses,_,marked,_=board(p,8)
    root=edge(0,0)
    clauses.extend([[addition(e)] for e in marked])
    clauses.append([deletion(root)])
    n=exact_count(clauses,[addition(e) for e in range(1024) if e not in marked ],4,3584)
    exact_count(clauses,[deletion(e) for e in range(1024) if e!=root],6,n)
    for x,star in enumerate(STARS):
        clauses.append([-(1281+x),*[addition(e) for e in star]])
        for e in star:
            others=[-source(j) for j in star if j!=e]
            clauses.extend([[-addition(e),*s] for s in combinations(others,6)])
    for e,(x,y) in enumerate(EDGES):
        clauses.extend(([-addition(e),-source(e)],[-deletion(e),source(e)]))
        for k in range(8):
            if (1<<k)!=(x^y):
                clauses.append([-addition(e),source(edge(x,k)),source(edge(y,k))])
    for sq in SQ:
        for i,j in combinations(sq,2):
            clauses.append([-addition(i),-addition(j)])
            clauses.append([-deletion(i),-deletion(j),*[addition(e) for e in sq if e not in (i,j)]])
        for co in combinations(sq,3):
            clauses.append([-deletion(j) for j in co])
        for e in sq:
            others=[j for j in sq if j!=e]
            clauses.append([-addition(e),*[-source(j) for j in others],*[deletion(j) for j in others]])
    return clauses

def model(p):
    cs=make(p)
    nv=max(abs(v) for c in cs for v in c)
    per_edge=[[] for _ in EDGES]
    for sq in SQ:
        # If the face is claimed as private, its nondeleted edges must be in the union.
        for d in sq:
            nv+=1; witness=nv
            per_edge[d].append(witness)
            cs.append([-witness,deletion(d)])
            for e in sq:
                if e!=d:
                    cs.extend(([-witness,-deletion(e)],[-witness,source(e),addition(e)]))
    for d,flags in enumerate(per_edge):
        for k in range(7):
            cs.append([-deletion(d),*flags[:k],*flags[k+1:]])
    # A shortest switch set occupies at most four edges of each vertex cut of size eight.
    # A union of five marked additions/deletions would shorten the odd source via one vertex.
    for x in range(256):
        es=[edge(x,k) for k in range(8)]
        # Additions form a matching and three cofacial deletions are already constrained.
        for five in combinations(es,5):
            cs.append([-deletion(e) for e in five])
            for e in five:
                cs.append([-addition(e),*[-deletion(j) for j in five if j!=e]])
    if p==3:
        # With three selected translates and one side addition, vertex
        # zero has degree exactly five by the signed field identity.
        # Choose axis 5 for its one extra source edge by symmetry.
        cs.append([source(edge(0,5))])
        for i in (1,2,3):
            x=1<<i
            pool=[source(edge(x ^ (1<<k),0)) for k in (4,5,6,7)]
            pool.extend([1281+x,1281+x+1])
            # Other marked directions are unusable for blockers.
            cs+=list(map(list,combinations(pool,5)))
            for k in (4,5,6,7):
                f=edge(x ^ (1<<k),0)
                cs.append([-source(f),deletion(f),deletion(edge(x,k)),deletion(edge(x+1,k))])
            for j in range(1,i):
                cs.append([-source(edge(x^(1<<j),0))])
            # Number of required new deletions in each disjoint pool.
            slots=[deletion(e)for k in (4,5,6,7)for e in
                   [edge(x^(1<<k),0),edge(x,k),edge(x+1,k)]]
            cs+=list(map(list,combinations(slots+[1281+x,1281+x+1],13)))
        exceptional=[1281+(1<<i)+s for i in (1,2,3)for s in (0,1)]
        chosen={e for i in (1,2,3)for k in (4,5,6,7)
                for x in [1<<i]for e in [edge(x^(1<<k),0),edge(x,k),edge(x+1,k)]}
        assert len(chosen)==36
        # At most the number of exceptional sites outside the pools
        # besides the anchor edge (insert unused slack booleans).
        others=[deletion(e)for e in range(1024)if e!=0 and e not in chosen]
        n=max(abs(z)for c in cs for z in c)
        exact_count(cs,[-z for z in exceptional]+[n+1,n+2]+others,6,n+2)
        # Four parallel or two lateral additions through this deletion
        # are already ruled out by the other two boards.
        for k in (5,6,7):
            cs.append([-addition(edge(1<<k,0)),-source(edge(0,k)),-source(edge(1,k))])
            cs.append([-addition(edge(1,k)),-source(edge(0,k)),-source(edge(1<<k,0))])
    return cs

