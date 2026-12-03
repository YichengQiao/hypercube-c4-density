"""Second placement and matching test of the negatives, direct positive graphs."""
from signatures import *
def construct(v):
    shapes=[]
    for W in (v[9:15],v[15:]):
        # bit i is the even endpoint with low bit deleted
        edges=set()
        for d,k in enumerate(W):
            for i in range(32):
                if k>>i&1:
                    x=i*2+i.bit_count()%2
                    edges.add((x,x^(1<<d)))
        assert len(edges)==132;shapes.append(edges)
    a=[u.bit_count()for u in v[9:15]];b=[u.bit_count()for u in v[15:]]
    assert min(sorted(32*x+y for x,y in zip(a,b)),sorted(32*x+y for x,y in zip(b,a)))==v[:6]
    adj={i:[]for i in range(64)if i.bit_count()%2==0}
    for x,y in sorted(shapes[0]&shapes[1]):adj[x].append(y)
    partner={}
    def go(u,seen):
        for j in adj[u]:
            if j in seen:continue
            seen.add(j)
            if j not in partner or go(partner[j],seen):
                partner[j]=u
                return True
        return False
    for x in adj:go(x,set())
    assert len(partner)<=27
    free=set(adj)-set(partner.values());blocked=set()
    while 1:
        nb={y for x in free for y in adj[x]}
        added={partner[y]for y in nb}
        blocked|=nb
        if not added-free:break
        free|=added
    sites=sorted(free|(set(range(64))-set(adj)-blocked))[:37]
    graph={tuple(sorted((u+64*j,v+64*j)))for j,E in enumerate(shapes)for u,v in E}
    graph.update((x,x+64)for x in sites)
    assert len(graph)==301
    for x in range(128):
        for i in range(7):
            for j in range(i):
                b=1<<i;c=1<<j
                if not x&(b|c):
                    assert not {(x,x+b),(x+c,x+b+c),(x,x+c),(x+b,x+b+c)}<=graph
    return sum(1<<x for x in sites)
def audit():
    start=cpu()
    old=J/'phase72'
    rows=json.loads(gzip.decompress((D/'sig13000000.json.gz').read_bytes()))['checked']
    assert [tuple(t[:6])for t in rows]==domain()
    assert all(t[8]or t[7]==t[6] for t in rows)
    bad=[t[:6]for t in rows if not t[8]]
    pos=[construct(t)if t[8]else None for t in rows]
    bank=subprocess.check_output([sys.executable,'-B',old/'bulk/sample.py','bank'])
    data=[[int(x)for x in t.split()][:6]for t in bank.splitlines()]+bad
    physical=''.join(' '.join(map(str,g))+'\n' for g in data).encode()
    source=(old/'far/probe.cpp').read_text().replace('105',str(len(bad))).replace('if(popcount(unpaired)<4)','if(popcount(unpaired)<5)').replace('popcount(z)>36','popcount(z)>37')
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'check'
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-o',exe],input=source.encode(),check=True)
        stdout=subprocess.check_output([exe,'2147483647','50'],input=physical,timeout=15)
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'far35.cpp','-o',exe],check=True)
        h35=subprocess.check_output([exe],input=bank)
    neg=[list(map(int,z.split()))for z in stdout.splitlines()]
    assert len(neg)==len(bad) and all(v[0]==v[1]>0 and not v[2]for v in neg)
    good=[t[:6]for t in rows if t[8] and min(85-x//32-x%32 for x in t[:6])>=37]
    remain=sorted(set(tuple(sorted(85-x//32-x%32 for x in t))for t in good))
    ck=dict(positive=pos,negative=[(q,v[0])for q,v in zip(bad,neg)],min35=h35.decode().splitlines(),remaining_signatures=len(good),remaining=remain)
    s=json.dumps(ck);dst=D/'screen.json'
    if '--record'in sys.argv:dst.write_text(json.dumps(dict(checked=ck,cpu_s=cpu()-start))+'\n')
    else:assert json.loads(s)==json.loads(dst.read_text())['checked']
    print(len(bad),len(good),len(remain),sum(t[0]for t in neg),cpu()-start)
if __name__=='__main__':audit()
