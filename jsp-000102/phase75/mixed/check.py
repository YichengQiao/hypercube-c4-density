"""Read the witness and certify its joining count independently of the search."""
from review import *
def controls():
    start=time.process_time()
    out=N/'n5.edges';E=load(out)
    s=stats(out);A=facet(E,7,0);B=facet(E,7,1)
    F={x for x in range(128)if (x,x+128)in E}
    assert all(not({u,v}<=F)for u,v in A&B)
    graph=[[]for _ in range(128)]
    for x,y in sorted(A&B):
        if x.bit_count()%2:x,y=y,x
        graph[x].append(y)
    mate={}
    def extend(x,seen):
        if x in seen:return False
        seen.add(x)
        for y in graph[x]:
            if y not in mate or extend(mate[y],seen):
                mate[y]=x;return True
        return False
    for x in range(128):
        if graph[x]:extend(x,set())
    edges=sorted([sorted(p)for p in mate.items()])
    assert len({x for p in edges for x in p})==2*len(edges)
    assert all(tuple(p)in A&B for p in edges)
    assert len(F)+len(edges)==128
    def test(es):
        adj=[set()for _ in range(256)]
        for x,y in es:adj[x].add(y);adj[y].add(x)
        return sum(k*(k-1)//2 for a,b in combinations(adj,2) for k in [len(a&b)])//2
    assert not test(E)
    z=min(set(range(128))-F)
    neg=test(E|{(z,z+128)})
    assert neg>0
    orig,inputs=info()
    assert orig==[[298,[[113,117,121,125]],False],[299,[[101,103,117,119]],False]]
    assert len(inputs)==50
    ck=dict(stats=s,matching=edges,origins=orig,negative=[z,z+128,neg])
    f=N/'check.json';obj=dict(checked=ck,cpu_s=time.process_time()-start)
    if '--record'in sys.argv:f.write_text(json.dumps(obj,indent=1)+'\n')
    assert json.loads(f.read_text())['checked']==ck
    print(s,'matching',len(edges),'negative',ck['negative'])
if __name__=='__main__':controls()
