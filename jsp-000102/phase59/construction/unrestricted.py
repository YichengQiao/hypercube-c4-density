"""Exactly optimize the contact with the original 84 points for 682-edge lifts by one deletion."""
import json
import resource
import sys
import time
from collections import deque
from pathlib import Path
from geometry import inputs,graph,verify_graph
HERE=Path(__file__).resolve().parent
def matching(G):
    adj={}
    for x,y in G:
        if x.bit_count()%2:x,y=y,x
        adj.setdefault(x,[]).append(y)
    mate={}
    def extend(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in mate or extend(mate[y],seen):
                mate[y]=x;return True
        return False
    for x in adj:extend(x,set())
    return sorted((min(x,y),max(x,y)) for y,x in mate.items())

def shore(G,R):
    # Capacities encode first minimum cover cardinality, then minimum old vertices in cover.
    N=130;s=128;t=129
    adj=[[] for _ in range(N)]
    def add(i,j,c):
        a=[j,c,None];b=[i,0,a];a[2]=b;adj[i].append(a);adj[j].append(b)
    for x in range(128):
        if x.bit_count()%2:add(x,t,256+(x in R))
        else:add(s,x,256+(x in R))
    for x,y in sorted(G):
        if x.bit_count()%2:x,y=y,x
        add(x,y,100000)
    value=0
    while True:
        prev={s:None};q=deque([s])
        while q and t not in prev:
            x=q.popleft()
            for a in adj[x]:
                if a[1] and a[0] not in prev:prev[a[0]]=a;q.append(a[0])
        if t not in prev:break
        v=t;es=[]
        while v!=s:es.append(prev[v]);v=prev[v][2][0]
        m=min(a[1] for a in es);value+=m
        for a in es:a[1]-=m;a[2][1]+=m
    C={x for x in range(128) if (x in prev) != bool(x.bit_count()%2)}
    assert all(not(x in C and y in C) for x,y in G)
    assert value==256*(128-len(C))+len(R-C)
    return C

def main(record):
    layers=[[inputs(s,k)[0] for k in range(n)] for s,n in enumerate((46,87))]
    R=inputs(0,0)[2]
    best=None;result=[]
    for i,L in enumerate(layers[0]):
      for j,U in enumerate(layers[1]):
        if i==j==0:continue
        common=L&U;mm=matching(common)
        assert len(mm)>=44
        if len(mm)>44:continue
        feasible=[]
        for e in mm:
            small=common-{e}
            if len(matching(small))!=43:continue
            C=shore(small,R)
            assert len(C)==85
            fixed,free,side=(L,U,0) if i else (U,L,1)
            z=graph(fixed,free-{e},C,side)
            assert len(z)==682 and verify_graph(z)[4]==0
            feasible.append([list(e),len(C&R)])
            score=(len(C&R),-i,-j,-e[0],-e[1])
            if best is None or score>best[0]:best=(score,z,[i,j,side,list(e),sorted(C)])
        result.append([i,j,feasible])
    report=dict(pairs=46*87-1,matching44=result,example=None if best is None else best[2],
                counts=None if best is None else verify_graph(best[1]))
    if record:
        (HERE/'unrestricted.json').write_text(json.dumps(dict(checked=report,cpu=time.process_time(),peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
        if best:(HERE/'unrestricted.edges').write_text(''.join(f'{x} {y}\n' for x,y in sorted(best[1])))
    else:
        assert json.loads((HERE/'unrestricted.json').read_bytes())['checked']==report
        if best:assert {tuple(map(int,l.split())) for l in (HERE/'unrestricted.edges').read_bytes().splitlines()}==best[1]
    print(len(result),sum(len(x[2]) for x in result),best[0] if best else None,time.process_time())
if __name__=='__main__':main('--record' in sys.argv)
