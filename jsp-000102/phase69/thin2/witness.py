"""Independently develop every relative Q5 isometry and check explicit 13-edge disjoint packings."""
import gzip,hashlib,itertools,json,sys,time
from pathlib import Path
D=Path(__file__).resolve().parent
def edge(k):
    i,r=divmod(k,16)
    x=(r&((1<<i)-1))|((r>>i)<<(i+1))
    return x,x+(1<<i)
E=[edge(k) for k in range(80)]
code={e:1<<k for k,e in enumerate(E)}
def graph(m):return [p for k,p in enumerate(E) if m>>k&1]
def match(w):
    adj=[[] for _ in range(32)]
    for x,y in graph(w):adj[x].append(y);adj[y].append(x)
    partner={}
    for root in range(32):
        if root.bit_count()%2:continue
        q=[root];last={root:None};end=None
        for x in q:
            for y in adj[x]:
                if y in last:continue
                last[y]=x
                if y not in partner:end=y;break
                z=partner[y];last[z]=y;q.append(z)
            if end is not None:break
        if end is None:continue
        while end is not None:
            x=last[end];partner[end]=x;partner[x]=end;end=last[x]
    return sorted((x,y) for x,y in partner.items() if x<y)
def build():
    source=json.loads((D.parents[1]/'phase63/nextfaces/high-five.json').read_bytes())
    large=[];small=[];hist=[]
    for n,w,m in source:
        if n not in (55,56):continue
        g=graph(w);degrees=[sum(v in p for p in g) for v in range(32)]
        v=[sum(y-x==2**k for x,y in g) for k in range(5)]
        if n==56:
            assert min(degrees)>=3 and not any(t%2 for t in v); large.append((g,m))
        elif all(t%2 for t in v):
            assert min(degrees)>=2
            zeros=[x for x,d in enumerate(degrees) if d==2]
            for x,y in itertools.combinations(zeros,2):
                if (x^y).bit_count()>2:small.append((w,x,y))
    assert len(large)==11 and len(small)==4
    bank=set();orbits=[set() for _ in large]
    for p in itertools.permutations(range(5)):
        ptr=[sum(1<<j for j in range(5) if x>>p[j]&1) for x in range(32)]
        for t in range(32):
            im=[v^t for v in ptr]
            cross={v:code[tuple(sorted((im[v[0]],im[v[1]])))] for v in E}
            for i,(g,n) in enumerate(large):orbits[i].add(sum(cross[a] for a in g))
    for orbit,(g,n) in zip(orbits,large,strict=True):
        assert len(orbit)==n and not bank&orbit;bank|=orbit
    assert len(bank)==10160
    records=[]
    for w,x,y in small:
        bad=sum(code[e] for e in graph(w) if x in e or y in e)
        for g in sorted(bank):
            if g&bad:continue
            T=match(w&g);assert len(T)>=13
            T=T[:13]; endpoints=[a for pair in T for a in pair]
            assert len(set(endpoints))==26 and set(T)<=set(graph(w))&set(graph(g))
            records.append([str(w),str(g),[x,y],[[a,b] for a,b in T]])
    assert len(records)==196
    return records
def main():
    c=time.process_time(); records=build();raw=json.dumps(records,separators=(',',':')).encode()
    chk=json.loads((D/'check.json').read_bytes())['checked']
    for r in chk['cases']:
        assert sum(int(x[0])==int(r['word'],16) and x[2]==r['holes'] for x in records)==r['candidates']
    f=D/'certificates.json.gz'
    ck=dict(count=len(records),sha256=hashlib.sha256(raw).hexdigest());cost=round(time.process_time()-c,4)
    if '--record' in sys.argv:
        f.write_bytes(gzip.compress(raw,mtime=0));(D/'witness.json').write_text(json.dumps(dict(checked=ck,cpu_seconds=cost),indent=1)+'\n')
    else:assert gzip.decompress(f.read_bytes())==raw and ck==json.loads((D/'witness.json').read_bytes())['checked']
    print(ck,cost)
if __name__=='__main__':main()

