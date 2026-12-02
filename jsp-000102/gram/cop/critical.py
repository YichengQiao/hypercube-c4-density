"""Archived triangle-free COP graphs and weighted critical independent sets."""
from collections import deque
from pathlib import Path

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parents[1]/"rounding"/"source"/"cop_terms_general.txt"


def terms():
    tokens=iter(SOURCE.read_text().split())
    assert next(tokens)=="TRIANGLEFREE_COP_V1"
    out=[]
    for _ in range(int(next(tokens))):
        t,n,m=(int(next(tokens)) for _ in range(3))
        ids=[int(next(tokens)) for _ in range(n)]
        scale=[int(next(tokens)) for _ in range(n)]
        assert len(set(ids))==n and min(scale)>=0
        adj=[set() for _ in range(n)]
        for _ in range(m):
            i,j=int(next(tokens)),int(next(tokens))
            assert 0<=i<j<n and j not in adj[i]
            adj[i].add(j); adj[j].add(i)
        assert all(not (adj[i]&adj[j]) for i in range(n) for j in adj[i])
        out.append((t,ids,scale,adj))
    assert next(tokens,None) is None and len(out)==35
    return out


def critical(adj,w):
    # Maximum deficiency z(I)-z(N(I)): min cut in the bipartite double.
    n=len(w)
    s,t=2*n,2*n+1
    g=[{} for _ in range(2*n+2)]
    def arc(i,j,c):
        g[i][j]=c
        g[j][i]=0
    for i,x in enumerate(w):
        arc(s,i,x); arc(n+i,t,x)
        for j in adj[i]:
            arc(i,n+j,sum(w)+1)
    while True:
        parent={s:-1}
        queue=deque([s])
        while queue and t not in parent:
            i=queue.popleft()
            for j,c in g[i].items():
                if c>1e-12 and j not in parent:
                    parent[j]=i; queue.append(j)
        if t not in parent:
            break
        j=t; inc=float("inf")
        while j!=s:
            i=parent[j];inc=min(inc,g[i][j]);j=i
        j=t
        while j!=s:
            i=parent[j];g[i][j]-=inc;g[j][i]+=inc;j=i
    subset={i for i in range(n) if i in parent}
    neighbors=set().union(*(adj[i] for i in subset))
    return sorted(subset-neighbors)


def signed(tup,S):
    _,ids,scale,adj=tup
    S=set(S)
    N=set().union(*(adj[i] for i in S))
    assert not S&N
    return {ids[i]:scale[i]*(int(i in S)-int(i in N)) for i in range(len(ids))}
