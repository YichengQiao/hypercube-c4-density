"""Rebuild chart-to-edge maps by literal vertices and verify every tight direction test."""
from gluing import *
from itertools import permutations,combinations
from functools import cache
from collections import Counter
def phys_edges(n):
    return [(x,x^(1<<k)) for k in range(n) for x in range(1<<n) if not x>>k&1]
E4=phys_edges(4);E7=phys_edges(7);sid={e:i for i,e in enumerate(E7)}
triples=list(combinations(range(6),3))
def clabel(v,axes):
    return sum(((v>>i)&1)<<j for i,j in enumerate(axes))
@cache
def isos():
    group=[]
    for p in permutations(range(3)):
        for sym in range(16):
            f=tuple(clabel(v,(*p,3))^sym for v in range(16))
            idx=tuple(E4.index(tuple(sorted((f[x],f[y])))) for x,y in E4)
            inv=tuple(f.index(x) for x in range(16))
            group.append((p,idx,inv))
    return group
@cache
def normal(w):
    nonzero=[e for e in range(32) if w>>e&1]
    return min((sum(1<<emap[j] for j in nonzero),p,s%16,s) for s,(p,emap,inv) in enumerate(isos()))
@cache
def chart(g):
    graph={e for j,e in enumerate(E7) if g[j//64]>>(j%64)&1}
    res=[]
    for tri in triples:
        active=sum(1<<a for a in tri)
        cells=[]
        for root in range(64):
            if root&active:continue
            vertex=tuple(root|clabel(s,(*tri,6)) for s in range(16))
            w=sum(1<<j for j,(x,y) in enumerate(E4) if (vertex[x],vertex[y]) in graph)
            key,p,shift,ii=normal(w)
            _,_,inv=isos()[ii]
            points=tuple(vertex[inv[x]] for x in range(16))
            slots=tuple(sid[tuple(sorted((points[x],points[y])))] for x,y in E4[:24])+tuple(384+x for x in points)
            assert len(set(slots))==40 and all(e<384 for e in slots[:24])
            holes=tuple(x%64 for x in points[:8]);assert len(set(holes))==8
            cells.append((key,p,holes,slots))
        res.append(cells)
    return res
@cache
def bit8(h,where):return sum(((h>>a)&1)<<k for k,a in enumerate(where))
@cache
def vectors(word):return tuple((word>>(5*i))&31 for i in range(4))
def inputs():
    cap={r[0]:r[1:] for r in json.loads(gzip.decompress((P/'conditional-prices.json.gz').read_bytes()))}
    gs=[tuple(r[:7]) for r in json.loads((P/'facet302.json').read_bytes())['classes']]
    book={}
    for l in gzip.decompress((P/'optimal302-tables.txt.gz').read_bytes()).splitlines():
        w,h,*v=map(int,l.split());book[w,h]=tuple(vectors(z) for z in v)
    return cap,gs,book
def physical_tight(i,h,gs,cap):
    assert h.bit_count()==14
    ts=[]
    for j,cells in enumerate(chart(gs[i])):
        specs=[(w,bit8(h,loc),p) for w,p,loc,mp in cells]
        goals=tuple(43 if a<3 else 39 for a in triples[j])+(85,)
        total=sum(cap[w][m] for w,m,p in specs)
        assert total>=sum(goals)
        if total==sum(goals):ts.append((j,specs,goals))
    return ts
def active_boards():
    for line in gzip.decompress((P/'filter302-open.txt.gz').read_bytes()).splitlines():
        i,h,gap=line.split();assert int(gap)==0;yield int(i),int(h,16)
def run(record):
    start=cpu();cap,gs,book=inputs()
    @cache
    def directions(w,h,p):return tuple(sorted({tuple(v[a] for a in p) for v in book[w,h]}))
    @cache
    def possible(families,goals):
        low=[0]*3;bits=1
        for qs in families:
            vs=directions(*qs);lo=[min(a[j] for a in vs) for j in range(3)]
            low=[x+y for x,y in zip(low,lo)]
            shifts=[sum((a[j]-lo[j])*65**j for j in range(3)) for a in vs]
            prev=bits;bits=0
            for s in shifts:bits|=prev<<s
        target=[x-y for x,y in zip(goals,low)]
        return min(target)>=0 and bool(bits>>sum(x*65**j for j,x in enumerate(target))&1)
    got=[];keys=set();ns=Counter();total=0
    for i,h in active_boards():
        ts=physical_tight(i,h,gs,cap);ns[len(ts)]+=1
        assert ts
        for _,r,_ in ts:keys.update((w,m) for w,m,p in r)
        if all(possible(tuple(sorted(r)),goal[:3]) for j,r,goal in ts):got.append([i,h])
        total+=1
    assert keys==set(book)
    prior=json.loads(gzip.decompress((P/'optimal302-open.json.gz').read_bytes()))
    assert got==prior
    checked=dict(inputs=total,partitions_per_board=dict(sorted(ns.items())),tight_partitions=sum(k*v for k,v in ns.items()),
        saturated_queries=len(keys),direction_pass=len(got))
    cost=dict(cpu_s=round(cpu()-start,4),peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    finish('layout302',checked,cost,record);print(checked,cost)
if __name__=='__main__':run('--record' in sys.argv)
