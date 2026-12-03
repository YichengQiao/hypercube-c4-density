"""Bipartite-copy capacity cut for the signed missing pair."""
import json
from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
import sys, time
import signed

def flow(edges, degrees):
    cap = [[0]*34 for _ in range(34)]
    for i,n in enumerate(degrees):
        cap[32][i]=n
        cap[16+i][33]=n
    for i,j in edges:
        cap[i][16+j]+=1
        cap[j][16+i]+=1
    g=[[j for j in range(34) if cap[i][j] or cap[j][i]] for i in range(34)]
    value=0
    while True:
        level=[-1]*34
        level[32]=0
        q=deque([32])
        while q:
            i=q.popleft()
            for j in g[i]:
                if cap[i][j] and level[j]<0:
                    level[j]=level[i]+1
                    q.append(j)
        if level[33]<0:break
        pos=[0]*34
        def dfs(i,a):
            if i==33:return a
            while pos[i]<len(g[i]):
                j=g[i][pos[i]]
                if level[j]==level[i]+1 and cap[i][j]:
                    f=dfs(j,min(a,cap[i][j]))
                    if f:
                        cap[i][j]-=f
                        cap[j][i]+=f
                        return f
                pos[i]+=1
            return 0
        while True:
            f=dfs(32,68)
            if not f:break
            value+=f
    S={i for i in range(16) if level[i]>=0}
    T={i for i in range(16) if level[16+i]>=0}
    # If necessary, verify the imbalance by directly summing the elementary cut.
    cut=sum(degrees[i] for i in range(16) if i not in S)+sum(degrees[i] for i in T)
    cut+=sum(int(i in S and j not in T)+int(j in S and i not in T) for i,j in edges)
    assert cut==value and value<=sum(degrees)==68
    return value,sorted(S),sorted(T)

def main():
    start=time.process_time()
    stat=Counter()
    facet=Counter()
    witnesses={}
    full=[]
    for e,L,r,terms,m in signed.configurations(True):
        v,S,T=flow(terms,m)
        name=(e,v==68)
        stat[name]+=1
        facet[e,sum(m[1::2]),v==68]+=1
        signs=[2*int(t in r[i][0])+int(t in r[j][0]) for t,(i,j) in enumerate(L)]
        full.append([e,L,signs,m,v,S,T])
        if v==68:
            h=[(i,j,z) for (i,j),z in zip(L,signs)]
            witnesses.setdefault(str(e),[h,m])
    data=dict(counts=[[a,b,n] for (a,b),n in sorted(stat.items())],
              singleton_endpoints=[[a,t,b,n] for (a,t,b),n in sorted(facet.items())],
              table_sha256=sha256(json.dumps(full,separators=(',',':')).encode()).hexdigest(),
              first_cut_survivors=witnesses)
    print(data['counts'],list(witnesses),round(time.process_time()-start,3))
    f=Path(__file__).with_name('cover.json')
    if '--record' in sys.argv:f.write_text(json.dumps(data,indent=1)+'\n')
    else:assert data==json.loads(f.read_bytes())

if __name__=='__main__':main()

