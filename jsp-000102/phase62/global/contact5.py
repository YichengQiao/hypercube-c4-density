"""Independent high-Q5 maxima from contact facets. Only the 345 scored labels are upstream."""
from pathlib import Path
from itertools import combinations
import argparse, gzip, hashlib, json, resource, subprocess, tempfile, time
from geometry import actual, edges

HERE=Path(__file__).resolve().parent
TRIPLE=HERE/'five.json'
def run():
    inp=HERE/'local.txt.gz'
    contacts,orbits=actual(tuple(map(int,line.split())) for line in gzip.decompress(inp.read_bytes()).splitlines())
    es=edges(4);ix={p:i for i,p in enumerate(es)}
    # Build the eight transverse faces directly by fixing one of the four base coordinates.
    faces=[]
    for i in range(4):
        rest=[d for d in range(5) if d!=i]
        for c in (0,1):
            row=[]
            for v,d0 in es:
                u=(c<<i)|sum(((v>>k)&1)<<a for k,a in enumerate(rest))
                d=rest[d0]
                row.append(64+(u&15) if d==4 else 32*(u>>4)+ix[u&15,d])
            faces.append(row)
    ints=[i for edge in es for i in edge]+[i for f in faces for i in f]+[len(orbits),len(contacts)]
    ints.extend(t for w,z,n in orbits for t in (w,z));ints.extend(t for w,z in sorted(contacts.items()) for t in (w,z))
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'solve'
        subprocess.run(['g++','-std=c++20','-O3',HERE/'contact5.cpp','-o',exe],check=True)
        out=subprocess.check_output([exe],input=' '.join(map(str,ints)),text=True)
    maxima=[list(map(int,row.split())) for row in out.splitlines()]
    primary=json.loads(TRIPLE.read_bytes())['checked']['anchored']
    assert [(r[0],r[-1]) for r in maxima]==[(r[0],r[2]) for r in primary]
    byaxis=[(x,i) for i in range(4) for x in range(16) if not (x>>i)&1]
    controls=[]
    for n,_,score,w1,w2,vert in primary:
        adj=[0]*32
        for k,w in enumerate((w1,w2)):
            for j,(v,d) in enumerate(byaxis):
                if (w>>j)&1:
                    u=v+16*k;adj[u]|=1<<d;adj[u^(1<<d)]|=1<<d
        for v in range(16):
            if vert>>v&1:adj[v]|=16;adj[16+v]|=16
        assert sum(v.bit_count() for v in adj)==2*n
        full=0
        for base in range(32):
            for i,j in combinations(range(5),2):
                if (base>>i)&1 or (base>>j)&1:continue
                full+=all((adj[v]>>d)&1 for v,d in [(base,i),(base,j),(base^(1<<i),j),(base^(1<<j),i)])
        assert full==0
        weights=[]
        for axes in combinations(range(5),4):
            other=next(d for d in range(5) if d not in axes)
            for bit in range(2):
                w=0
                for k,(v,d) in enumerate(es):
                    u=(bit<<other)|sum(((v>>j)&1)<<a for j,a in enumerate(axes))
                    w|=((adj[u]>>axes[d])&1)<<k
                weights.append(contacts[w])
        assert sum(weights)==score
        controls.append([n,full,weights])
    return dict(contact_table_sha256=hashlib.sha256(inp.read_bytes()).hexdigest(),marked=345,
                check_rows=maxima,physical_witnesses=controls)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');a=p.parse_args()
    start=time.monotonic();data=run();r=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=[round(time.process_time()+r.ru_stime+r.ru_utime,3),round(time.monotonic()-start,3),r.ru_maxrss]
    f=HERE/'contact5.json'
    if a.record:f.write_text(json.dumps(dict(checked=data,cost=cost),indent=1)+'\n')
    else:assert data==json.loads(f.read_bytes())['checked']
    print(data['check_rows'],cost)
