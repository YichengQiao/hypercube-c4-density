"""Partial vertex-cover lower bounds witnessed by a bounded-degree subgraph."""
from color import D,ED,describe,glue
from physical import shores
from collections import deque
import json,sys,random
def graph(name):
    r=[tuple(map(int,l.split())) for l in (D/name).read_text().splitlines()]
    assert len(r)==len(set(r));g=set(r);a,b=shores(g,7)
    assert describe(g,8)['squares'][4]==0
    return g,a,b
def flow(edges,t):
    n=130;cap=[{} for _ in range(n)]
    def add(x,y,c):
        cap[x][y]=c;cap[y][x]=0
    for v in range(128):
        if v.bit_count()%2:add(v,129,t)
        else:add(128,v,t)
    for a,b in edges:
        if a.bit_count()%2:a,b=b,a
        add(a,b,1)
    while True:
        par={128:-1};q=deque([128])
        while q and 129 not in par:
            u=q.popleft()
            for v,c in cap[u].items():
                if c and v not in par:par[v]=u;q.append(v)
        if 129 not in par:break
        u=129
        while u!=128:
            v=par[u];cap[v][u]-=1;cap[u][v]+=1;u=v
    return [i for i,(a,b) in enumerate(ED) if (a,b) in edges and (cap[b][a] if not a.bit_count()%2 else cap[a][b])==1]
def improve(edges):
    adj=[set() for _ in range(128)]
    for x,y in edges:adj[x].add(y);adj[y].add(x)
    rng=random.Random(65);_,a,b=graph('alternate.edges');opt,_=glue(a,b)
    initial={x for x in range(128) if (x,x+128) not in opt};best=(999,[])
    for run in range(180):
        c=set(initial);order=list(c);rng.shuffle(order)
        while len(c)>43:
            v=min(order,key=lambda x:len(adj[x]-c) if x in c else 1000);c.remove(v)
        for step in range(25):
            unavailable=set(range(128))-c
            loss={v:len(adj[v]-c) for v in c};gain={v:len(adj[v]-c) for v in unavailable}
            value=sum(x not in c and y not in c for x,y in edges)
            if value<best[0]:best=(value,sorted(c))
            if step%5==4:
                x=rng.choice(sorted(c));y=rng.choice(sorted(unavailable))
            else:
                _,x,y=min((loss[x]-gain[y]-int(y in adj[x]),x,y) for x in c for y in unavailable)
            c.remove(x);c.add(y)
        if best[0]<=8:break
    return best
def verify(z):
    g,a,b=graph('alternate.edges');common=a&b;assert len(a)==298 and len(b)==300
    for t,ids in enumerate(z['edges_by_capacity'][1:],1):
        edges=[ED[e] for e in ids];assert len(edges)==len(set(edges)) and set(edges)<=common
        assert all(sum(v in e for e in edges)<=t for v in range(128))
    lower=max(len(v)-43*t for t,v in enumerate(z['edges_by_capacity']))
    cov=set(z['cover']);assert len(cov)==43
    upper=sum(x not in cov and y not in cov for x,y in common)
    assert (lower,upper)==tuple(z['bounds']);return lower,upper
def generate():
    g,a,b=graph('alternate.edges');common=a&b
    vals=[[]]+[flow(common,t) for t in range(1,8)]
    upper,c=improve(common);m=max(len(v)-43*t for t,v in enumerate(vals))
    z=dict(edges_by_capacity=vals,cover=c,bounds=[m,upper]);verify(z)
    (D/'matching-capacity.json').write_text(json.dumps(z,separators=(',',':'))+'\n')
if __name__=='__main__':
    if '--write'in sys.argv:generate()
    z=json.loads((D/'matching-capacity.json').read_text());print(verify(z),[len(x) for x in z['edges_by_capacity']])
