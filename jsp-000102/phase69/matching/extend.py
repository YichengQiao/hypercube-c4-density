"""Join whole lower-prism orbits to any two extremal far sheets, any 36+85 crossings."""
from outer import *
def bank(g):
    s=[0]*6
    for x,y in physical(g):
        d=(x^y).bit_length()-1;s[d]|=1<<(x if x.bit_count()%2==0 else y)
    return s
def solve_witness(low,high,Z,fs,Y):
    count=0;near=set();far=set(); cert=[]
    def build(low,high,Z):
        return physical(low)|{(x+64,y+64) for x,y in physical(high)}|{(x,x+64) for x in range(64) if Z>>x&1}
    def decode(v):
        return {tuple(sorted((x,x^(1<<d)))) for d,w in enumerate(v) for x in range(64) if w>>x&1}
    near=build(low,high,Z);far=decode(fs[0])|{(x+64,y+64) for x,y in decode(fs[1])}|{(x,x+64) for x in range(64) if Y>>x&1}
    common=near&far; left={x for x in range(128) if x.bit_count()%2==0};adj={x:set() for x in left}
    for x,y in common:
        if x not in left:x,y=y,x
        adj[x].add(y)
    mate={}
    def augment(x,seen):
        for y in adj[x]-seen:
            seen.add(y)
            if y not in mate or augment(mate[y],seen):mate[y]=x;return True
        return False
    for x in left:augment(x,set())
    R=left-set(mate.values());S=set()
    while True:
        ns=set().union(*(adj[x] for x in R));nr=R|{mate[y] for y in ns if y in mate}
        if nr==R and ns==S:break
        R,S=nr,ns
    sites=R|(set(range(128))-left-S)
    assert len(sites)>=85 and len(sites)==128-len(mate)
    graph=near|{(x+128,y+128) for x,y in far}|{(x,x+128) for x in sorted(sites)[:85]}
    assert len(graph)==683
    for i,j in itertools.combinations([1<<a for a in range(8)],2):
        for x in range(256):
            if not x&(i|j):assert not {(x,x+i),(x,x+j),(x+i,x+i+j),(x+j,x+i+j)}<=graph
    return sorted(graph)
def run():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('limit',type=int);p.add_argument('--record',action='store_true');p.add_argument('--shard',type=int,default=-1);p.add_argument('--tail',action='store_true');arg=p.parse_args()
    start=cpu(); nears=data(); inputs=json.loads(gzip.decompress((D/'nears.json.gz').read_bytes()))
    c=Counter(r[0] for r in inputs['rows'])
    ids=[i for i,z in enumerate(inputs['rows']) if c[z[0]]<=arg.limit]
    if arg.shard>=0:
        assert arg.limit==12 and arg.shard<7
        eligible=[i for i,z in enumerate(inputs['rows']) if c[z[0]]>arg.limit]
        ids=eligible[arg.shard::7]
    if arg.tail:
        files=[D/'extend-12.json']+[D/f'shard-{i}.json' for i in range(7)]
        ids=sorted({j for pth in files for j in json.loads(pth.read_bytes())['checked']['open_ids']})
    atlas=json.loads(gzip.decompress((J/'phase64/census/atlas132.json.gz').read_bytes()))['graphs']
    path=J/'phase68/construction'
    Hs={i:((~inputs['roots'][inputs['rows'][i][0]][5])&0xffffffff)|(((~inputs['rows'][i][-2])&0xffffffff)<<32) for i in ids}
    assert all(x.bit_count()==12 for x in Hs.values())
    with tempfile.TemporaryDirectory() as td:
        t=Path(td)
        for n in ('far','joint','covers'):
            subprocess.run(['g++','-O3','-std=c++20','-march=native',path/(n+'.cpp'),'-o',t/n],check=True)
        (t/'a').write_text(textrows([[i,*adjacency(b[:6])] for i,b in enumerate(atlas)]))
        (t/'near').write_text(textrows([[i,0,*adjacency(nears[i][0]),*adjacency(nears[i][1])] for i in ids]))
        rr=subprocess.run([t/'far',t/'a',t/'near',t/'p'],capture_output=True,check=True)
        tabs={i:{} for i in ids};freq=Counter()
        for li in (t/'p').read_text().splitlines():
            tag,*v=li.split();i,*w=map(int,v)
            if tag=='T':tabs[i][tuple(w[:6])]=[w[6],w[13]]
            else:freq[w[1]]+=1
        rows=[]
        for i in ids:
            U,V=nears[i];dirs=[x.bit_count()+y.bit_count() for x,y in zip(U,V)]
            table=tabs[i];pairs=[]
            for u in table:
                v=tuple(85-x-y for x,y in zip(dirs,u))
                if v in table and table[u][0]+table[v][1]<=43:
                    pairs.append([*u,*v,table[u][0],table[v][1]])
            rows.append([i,Hs[i],*bank(U),*bank(V),len(pairs)]);rows+=pairs
        (t/'b').write_text(textrows(rows));subprocess.run([t/'joint',t/'a',t/'b',t/'j'],check=True)
        summary=[];rem=[]
        for li in (t/'j').read_text().splitlines():
            tag,*w=li.split()
            if tag=='B':summary.append(w)
            else:rem.append(list(map(int,w)))
        r=[[i,Hs[i],*bank(nears[i][0]),*bank(nears[i][1]),*f] for i,*f in rem]
        (t/'r').write_text(textrows(r));subprocess.run([t/'covers',t/'r',t/'c','10000'],check=True)
        cout=[list(map(int,li.split())) for li in (t/'c').read_text().splitlines()]
        flags={}
        if arg.tail:
            crows=[row for row,ans in zip(r,cout,strict=True) if ans[3]]
            subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'three.cpp','-o',t/'three'],check=True)
            ans=subprocess.check_output([t/'three'],input=textrows(crows).encode()).splitlines()
            totals=[list(map(int,x.split())) for x in ans]
            assert len(totals)==len(crows)
            for physical,z in zip(crows,totals):
                if z[1]:
                    code=physical[0];fs=physical[14:];Y=sum(1<<x for x in [i for i in range(64) if z[5]>>i&1][:36])
                    g=solve_witness(*nears[code],((1<<64)-1)^Hs[code],(fs[:6],fs[6:]),Y)
                    (D/'found-683.edges').write_text(''.join(f'{x} {y}\\n' for x,y in g))
                    raise RuntimeError('verified 683 graph in tail')
            flags=dict(rows=len(crows),nodes=sum(x[2] for x in totals),sha256=hashlib.sha256(dump([crows,totals])).hexdigest())
            if arg.record:(D/'tail-physical.json.gz').write_bytes(gzip.compress(dump([crows,totals]),mtime=0))
            else:assert json.loads(gzip.decompress((D/'tail-physical.json.gz').read_bytes()))==[crows,totals]
    incomplete={int(v[0]) for v in summary if v[2]=='CAPPED'}
    for raw,ans in zip(rem,cout,strict=True):
        i,*f=raw;idx,nodes,leaves,capped,best,Y=ans;assert i==idx
        if capped and not arg.tail:incomplete.add(i)
        if best<=43:
            g=solve_witness(*nears[i],((1<<64)-1)^Hs[i],(f[:6],f[6:]),Y)
            (D/'found-683.edges').write_text(''.join(f'{x} {y}\n' for x,y in g));raise RuntimeError('verified 683 graph')
    roots=sorted({inputs['rows'][i][0] for i in ids}); still=sorted({inputs['rows'][i][0] for i in incomplete})
    ck=dict(charts=len(ids),chart_ids=ids,root_ids=roots,open_ids=sorted(incomplete),open_roots=still,
       far_layer_floors=sorted(freq.items()),joint=summary,remaining_pairs=len(rem),covers_nodes=sum(v[1] for v in cout),
       far_choices=sum(v[2] for v in cout),cover_summary=sorted(Counter((v[3],v[4]) for v in cout).items()),
       full_physical_verification_sha=hashlib.sha256(dump([rem,cout])).hexdigest())
    if arg.tail:ck['extra_physical']=flags
    ck=json.loads(dump(ck));use=dict(cpu_seconds=round(cpu()-start,3),largest_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    out=D/(f'shard-{arg.shard}.json' if arg.shard>=0 else f'extend-{arg.limit}.json')
    if arg.tail:out=D/'tail.json'
    if arg.record:out.write_text(json.dumps(dict(checked=ck,usage=use),indent=1)+'\n')
    else:assert json.loads(out.read_bytes())['checked']==ck
    print('charts',len(ids),'roots',len(roots),'open',len(incomplete),'terminal pairs',len(rem),'far choices',ck['far_choices'],'cpu',use,flush=True)
if __name__=='__main__':run()
