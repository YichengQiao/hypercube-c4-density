"""Physical prism intersections for the four-plus-eight hole split."""
from project import *
def get():
    src=J/'phase68/cuts/isolated'; rows=json.loads((src/'universal.json').read_bytes())['checked']['orbits_and_minimizers']
    seed={0,15,22,25}; E=[(x,x^(1<<i)) for i in range(5) for x in range(32) if not x>>i&1]
    catalog=json.loads(gzip.decompress((D/'boards.json.gz').read_bytes()))
    keep=[(h,*e) for _,h,*e in catalog if (h&0xffffffff).bit_count()==4]
    H,={h&0xffffffff for h,*_ in keep}
    def slot(x,i):return (x%2**i)|((x>>(i+1))<<i)
    for p in itertools.permutations(range(5)):
        im=[sum((x>>i&1)<<p[i] for i in range(5)) for x in range(32)]
        for t in range(32):
            image=[y^t for y in im]
            if sum(1<<image[x] for x in seed)==H: break
        else: continue
        break
    assert sum(1<<image[x] for x in seed)==H
    roots=[]
    for w,*_ in rows:
        w=int(w,16);g=[0]*5+[0xffffffff^H]
        for j,(x,y) in enumerate(E):
            d=(image[x]^image[y]).bit_length()-1
            free=not(seed&{x,y})
            for layer,on in enumerate((bool(w>>j&1),not free or not(w>>j&1))):
                if on:g[d]|=1<<slot(image[x]+layer*32,d)
        assert list(map(int.bit_count,g))==[20]*5+[28];roots.append(g)
    atlas=json.loads(gzip.decompress((J/'phase64/census/atlas132.json.gz').read_bytes()))['graphs']
    return H,roots,[g[:6] for g in atlas],sorted({(h>>32,*e[:5]) for h,*e in keep})
def physical(g):
    return {(x,x^(1<<i)) for x in range(64) for i in range(6) if not (x>>i)&1 and (g[i]>>((x%2**i)|((x>>(i+1))<<i)))&1}
def matchcert(a,b):
    E=physical(a)&physical(b); adj={x:[] for x in range(64) if x.bit_count()%2==0}
    for x,y in E:
        if x not in adj:x,y=y,x
        adj[x].append(y)
    pair={}
    def dfs(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in pair or dfs(pair[y],seen):pair[y]=x;return True
        return False
    for x in adj:dfs(x,set())
    R=set(adj)-set(pair.values());S=set()
    while True:
        ns={y for x in R for y in adj[x]};nr=R|{pair[y] for y in ns if y in pair}
        if nr==R and ns==S:break
        R,S=nr,ns
    C=(set(adj)-R)|S;assert len(C)==len(pair) and all({x,y}&C for x,y in E)
    return len(C),sorted(C)
def run():
    start=cpu(); H,roots,atlas,filters=get()
    payload=' '.join(map(str,(H,len(roots),len(atlas),len(filters))))+'\n'+''.join(' '.join(map(str,r))+'\n' for r in roots+atlas+filters)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'a';subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'prisms.cpp','-o',exe],check=True);result=subprocess.check_output([exe],input=payload.encode())
    rows=[]
    for line in result.splitlines():
        a=list(map(int,line.split())); spec=a[:5];n,nroot,nfar,best=a[5:9];counts=a[9:37];g,h=a[37:43],a[43:]
        assert len(h)==6 and sum(counts)==len(roots)*n
        m,cover=matchcert(g,h);assert min(m,27)==best
        rows.append(dict(counts=spec,high_placements=n,lower_orbits_with_solution=nroot,high_types_with_solution=nfar,witness_matching_exact=m,min_censored=best,matching_hist_to27=counts,witness=[g,h],cover=cover))
    ck=dict(lower=hex(H),lower_orbits=len(roots),upper_unpointed_orbits=len(atlas),filter_keys=len(filters),rows=rows)
    cost=dict(cpu_seconds=round(cpu()-start,3),child_peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if '--record' in sys.argv:(D/'k4.json').write_text(json.dumps(dict(checked=ck,usage=cost),indent=1)+'\n')
    else:assert json.loads((D/'k4.json').read_bytes())['checked']==ck
    print([(r['counts'],r['high_placements'],r['witness_matching_exact'],r['matching_hist_to27'][26],r['lower_orbits_with_solution']) for r in rows],cost)
if __name__=='__main__':run()


