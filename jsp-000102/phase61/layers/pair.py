"""All relative isometries for complementary marked-facet spectra; emit physical winners."""
from find import *
from collections import defaultdict

def word(G):
    bank=[0]*7
    for x,y in G:
        d=(x^y).bit_length()-1;v=x if x.bit_count()%2==0 else y
        bank[d]|=1<<(v%64)
    return bank

def act(G,t,p):
    labels=[t^sum(1<<p[d] for d in range(7) if x>>d&1) for x in range(128)]
    return {tuple(sorted((labels[x],labels[y]))) for x,y in G}

def join(L,U):
    common=L&U
    adj={x:[] for x in range(128) if x.bit_count()%2==0}
    for x,y in sorted(common):
        if x not in adj:x,y=y,x
        adj[x].append(y)
    right={};left={}
    def visit(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in right or visit(right[y],seen):
                right[y]=x;left[x]=y;return True
        return False
    for x in adj:visit(x,set())
    reachable=set(adj)-left.keys();hit=set();queue=list(reachable)
    while queue:
        for y in adj[queue.pop()]:
            if y in hit:continue
            hit.add(y)
            if y in right and right[y] not in reachable:
                reachable.add(right[y]);queue.append(right[y])
    C=reachable|{x for x in range(128) if x.bit_count()&1 and x not in hit}
    assert len(C)==128-len(right) and all(x not in C or y not in C for x,y in common)
    return L|{(x+128,y+128) for x,y in U}|{(x,x+128) for x in C},len(right)

def run(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});wall=time.monotonic()
    gs=list(records((P/'spins.txt').read_bytes()));lines=[str(len(gs))]
    for G in gs:
        h,d,n,_,_=role(G)
        labels=[2 if i==h else int(i in n) for i in range(7)]
        lines.append(' '.join(map(str,[len(G),*labels,*word(G)])))
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'scan'
        subprocess.run(['g++','-std=c++20','-O3','-mpopcnt',str(P/'pair.cpp'),'-o',exe],check=True)
        raw=subprocess.check_output([exe],input=('\n'.join(lines)+'\n').encode())
    classes=[];maps=[];pairs=[];counts=Counter();best={}
    for l in raw.splitlines():
        code,*fields=l.split();r=list(map(int,fields))
        if code==b'C':classes.append(r)
        elif code==b'I':maps+=r
        else:
            assert code==b'P';i,j,nu,t,*p=r;sector=classes[i][0]
            counts[sector,nu]+=1
            if sector not in best or nu<best[sector][2]:best[sector]=r
            pairs.append(r)
    K=[]
    for e,k,t,*p in classes:K.append(act(gs[k],t,p))
    result=[]
    for e,r in sorted(best.items()):
        i,j,n,t,*p=r;L=K[i];U=act(K[j],t,p);graph,m=join(L,U);assert n==m
        ds=[sum(x^y==1<<d for x,y in graph) for d in range(8)]
        q=square_hist(graph,8);assert q[4]==0 and ds[:7]==[85]*6+[88]
        name=f'paired-{e}-{598-e}.edges'
        save(name,raw_edges(graph),record)
        result.append(dict(file=name,classes=[i,j],sources=[classes[i],classes[j]],row=r,
                           edge_count=len(graph),spectrum=ds,squares=q))
        if len(graph)>=683:print('FOUND',name,flush=True)
    import gzip
    if record:(P/'pair-rows.txt.gz').write_bytes(gzip.compress(raw,mtime=0))
    else:assert gzip.decompress((P/'pair-rows.txt.gz').read_bytes())==raw
    check=dict(class_counts=sorted(Counter(r[0] for r in classes).items()),
        hist=[[e,n,v] for (e,n),v in sorted(counts.items())],pairs=len(pairs),placements=len(pairs)*4608,
        winners=result,uncompressed_sha256=hashlib.sha256(raw).hexdigest())
    check=json.loads(json.dumps(check))
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    usage=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-wall,3),peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    if record:(P/'pair.json').write_text(json.dumps(dict(checked=check,cost=usage),indent=1)+'\n')
    else:assert json.loads((P/'pair.json').read_bytes())['checked']==check
    print(check['class_counts'],check['pairs'],check['placements'],[(r['file'],r['edge_count']) for r in result],usage)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');run(p.parse_args().record)
