"""Exact enumeration of graphs whose 51-edge designated column is not maximal."""
from collect import *
import itertools
def run():
    t=cpu();K=J/'phase69/near248'
    source=read(K/'catalogue.json.gz')['checked']
    charts=read(K/'classes.json.gz')
    pairs=[(x+z,x+z+(1<<i))for x in range(64)for i in range(6)if not x>>i&1 for z in [0,64]]
    info={};rows=[];total=0;classes=0
    for i,w,mult in source['representatives']:
        H,v,_=charts[i];H=int(H,16)
        seen={x for x in range(64)if H>>x&1}
        assert len(seen)==12 and all(sum(x>>j&1 for x in seen)==6 for j in range(6))
        if i not in info:
            options=[]
            for p in itertools.permutations(range(6)):
                if any(v[k]!=v[p[k]]for k in range(6)):continue
                T=[sum((x>>k&1)<<p[k]for k in range(6))for x in range(64)]
                for target in seen:
                    t0=target^T[min(seen)]
                    if {T[x]^t0 for x in seen}!=seen:continue
                    for s in (0,64):
                        options.append([T[x%64]^t0^(x&64)^s for x in range(128)])
            info[i]=options
        G={r for k,r in enumerate(pairs)if int(w,16)>>k&1};assert len(G)==248
        perms=[u for u in info[i] if all(tuple(sorted((u[x],u[y]))) in G for x,y in G)]
        assert mult*len(perms)==len(info[i])
        z=set(range(64))-seen;qs=[]
        while z:
            x=min(z)
            P={u[x]%64 for u in perms};assert P<=z
            z-=P;qs.append([x,len(P)])
        classes+=len(qs);total+=92160//len(perms)*52
        rows.append([i,w,qs])
    assert total==52*source['with_heavy_axis_fixed']
    result=dict(rows=rows,graphs_fixed_axis=total,classes=classes)
    dest=D/'unsat.json.gz'
    if '--record'in sys.argv:dest.write_bytes(gzip.compress(json.dumps(dict(checked=result,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
    else:assert read(dest)['checked']==result
    print(classes,total,cpu()-t)
if __name__=='__main__':run()
