"""Independent physical checks of the facets, the entire threshold-45 scan and the unique cover."""
import collections,gzip,hashlib,itertools,json,resource,subprocess,sys,tempfile,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
sys.path.insert(0,str(J.parent/'verification'))
from verify import audit
sys.path.insert(0,str(J/'phase56/layers-a'))
from pool import new_facets,source

def ekey(x,j):return x,x^1<<j
def row(g):
    s=bytearray(128)
    for a,b in g:s[a]|=a^b;s[b]|=a^b
    return bytes(s)
def extant(w):
    return {ekey(x,i) for x in range(128) for i in range(7) if not(x>>i&1) and w[x]>>i&1}
def colors(w):
    d=[v.bit_count() for v in w]
    t=[sum(d[y] for i in range(7) if w[x]>>i&1 for y in [x^1<<i]) for x in range(128)]
    u=[sum(t[x^1<<i] for i in range(7) if w[x]>>i&1) for x in range(128)]
    return tuple(sorted((d[x],t[x],u[x]) for x in range(128)))
def exact_iso(w,z):
    # Enumerate all rooted maps at one minimum-degree source vertex. Its image
    # must have the same incident status and degree at each signed cube neighbor.
    x=min(range(128),key=lambda v:w[v].bit_count());d=[m.bit_count() for m in w];D=[m.bit_count() for m in z]
    for y in range(128):
        if d[x]!=D[y]:continue
        options=[[j for j in range(7) if d[x^1<<i]==D[y^1<<j] and (w[x]>>i&1)==(z[y]>>j&1)] for i in range(7)]
        for p in itertools.product(*options):
            if len(set(p))!=7:continue
            perm=[sum((v>>i&1)<<p[i] for i in range(7)) for v in range(128)]
            if all(perm[w[v]]==z[y^perm[v^x]] for v in range(128)):return True
    return False
def dual(es):
    # BFS along alternating paths. The unreachable even and reachable odd
    # vertices form an explicit cover once no augmentation remains.
    left={v for v in range(128) if v.bit_count()%2==0}
    nbr={v:set() for v in left}
    for a,b in es:
        if a not in left:a,b=b,a
        nbr[a].add(b)
    mate={}
    while True:
        prev={v:None for v in left if v not in mate};q=list(prev);index=0;end=None
        while index<len(q) and end is None:
            v=q[index];index+=1
            for y in nbr[v]:
                if y in prev or mate.get(v)==y:continue
                prev[y]=v
                if y not in mate:end=y;break
                w=mate[y];prev[w]=y;q.append(w)
        if end is None:break
        y=end
        while y is not None:
            v=prev[y];prev_y=prev[v];mate[y]=v;mate[v]=y;y=prev_y
    cover={x for x in range(128) if (x in left)!=(x in prev)}
    assert len(cover)==len(mate)//2 and all(x in cover or y in cover for x,y in es)
    return len(cover),cover

def main(record):
    t=time.monotonic();base=J/'phase56/formal/A-one-square.edges';raw=base.read_bytes();near={tuple(map(int,l.split())) for l in raw.splitlines()}
    out={'input_sha256':hashlib.sha256(raw).hexdigest()};old=source()[1]
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);more,_=new_facets(tmp);pool=set(old)|set(more)
        old299=sorted(w for w in pool if sum(m.bit_count() for m in w)==598)
        lut=collections.defaultdict(list)
        for w in old299:lut[colors(w)].append(w)
        physical=[];donors=[];labels=collections.defaultdict(list);source_counts=[]
        for s in (0,1):
            h={(x-128*s,y-128*s) for x,y in near if x>>7==y>>7==s};donors.append(h)
            states=json.loads((HERE/f'facet-{s}.json').read_bytes());pk=[];new=0
            for a,d in states:
                added={ekey(e//8,e%8) for e in a};removed={ekey(e//8,e%8) for e in d}
                g=h-removed|added
                assert not h&added and removed<=h and len(a)==len(d)<=8
                check=audit([list(e) for e in g],7,299);assert check['accepted'] and check['coordinate_faces_checked']==672
                w=row(g);key=colors(w)
                assert not any(exact_iso(w,v) for v in labels[key]);labels[key].append(w)
                if not any(exact_iso(w,v) for v in lut[key]):new+=1
                pk.append(w)
            physical.extend(pk);source_counts.append([len(pk),new])
        assert source_counts==[[46,45],[87,84]]
        rawcanon=subprocess.check_output([tmp/'canon'],input=b''.join(physical))
        normalized={rawcanon[i:i+128] for i in range(0,len(rawcanon),128)}
        extra=sorted(normalized-set(old299));assert len(extra)==sum(x[1] for x in source_counts)
        words=old299+extra
        payload=[f'{len(words)} {len(old299)}']
        for w in words:
            banks=[sum(1<<(x%64) for x in range(128) if x.bit_count()%2==0 and w[x]>>i&1) for i in range(7)]
            payload.append(' '.join(map(str,banks)))
        subprocess.run(['g++','-std=c++20','-O3','-mpopcnt',HERE/'critical_scan.cpp','-o',tmp/'solve'],check=True)
        stdout=subprocess.check_output([tmp/'solve'],input=('\n'.join(payload)+'\n').encode()).decode().splitlines()
        crit=[];totals=[]
        for line in stdout:
            kind,*values=line.split();v=list(map(int,values))
            (crit if kind=='critical' else totals).append(v)
        oldresult=json.loads((HERE/'complete.json').read_bytes())['checked']['permuted']
        assert len(crit)==1 and [v[1] for v in sorted(totals)]==[v['alignments'] for v in oldresult['strata']]
        [i,j,h,sh,nu,*p]=crit[0];assert nu==44
        primary=json.loads((HERE/'critical.json').read_bytes());assert [i,j,h,sh,p]==primary[0][:5]
        mapping=[sh^sum((v>>i&1)<<p[i] for i in range(7)) for v in range(128)]
        bottom=extant(words[i]);top={tuple(sorted((mapping[x],mapping[y]))) for x,y in extant(words[j])};inter=bottom&top
        forced=[e for e in sorted(inter) if dual(inter-{e})[0]<44];assert len(forced)==1
        es=inter-set(forced);value,cover=dual(es);assert value==43
        forced_costs=[]
        for x in sorted(cover):
            neighbors={y if x==u else u for u,y in es if x in (u,y)}
            rem={e for e in es if not neighbors.intersection(e)}
            forced_costs.append(len(neighbors)+dual(rem)[0])
        assert min(forced_costs)>43
        G=bottom|{(128+x,128+y) for x,y in top}|{(x,x+128) for x in range(128) if x not in cover}
        check=audit([list(e) for e in G],8,683)
        assert not check['accepted'] and check['four_cycles_via_common_neighbors']==1 and check['face_histogram_0_through_4']==[0,295,6,1490,1]
        saved={tuple(map(int,l.split())) for l in (HERE/'one-square.edges').read_text().splitlines()}
        assert G==saved==near
        # Controls for the actual local enumerator, including a graph admitting a strict improvement.
        subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',HERE/'local.cpp','-o',tmp/'local'],check=True)
        drop=min(donors[0]);spr=''.join(f'{x} {y}\n' for x,y in sorted(near-{drop})).encode()
        hit=subprocess.check_output([tmp/'local','1','0','100000'],input=spr).splitlines()
        addededge=8*drop[0]+(drop[0]^drop[1]).bit_length()-1
        assert f'1 0 {addededge}'.encode() in hit
        bad=near|{(0,1),(0,2),(1,3),(2,3)}
        err=subprocess.run([tmp/'local','1','0','100000'],input=''.join(f'{x} {y}\n' for x,y in bad).encode(),capture_output=True)
        assert err.returncode==3
        out.update(sides=source_counts,threshold_rows=totals,
                   critical=crit,common_edges=len(inter),essential_edges=forced,
                   forced_cover_costs=sorted(collections.Counter(forced_costs).items()),cover_size=value,
                   physical_cycle=check['first_four_cycle'],positive_trade_added=addededge,negative_exit=err.returncode)
    out=json.loads(json.dumps(out))
    target=HERE/'audit.json'
    if record:target.write_text(json.dumps(dict(checked=out,cost={'cpu_s':sum(sum(resource.getrusage(r)[:2]) for r in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)),
                          'wall_s':time.monotonic()-t,'peak_rss_kib':max(resource.getrusage(r).ru_maxrss for r in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))}),indent=2)+'\n')
    else:assert out==json.loads(target.read_bytes())['checked']
    print(json.dumps(out))
if __name__=='__main__':main('--record' in sys.argv)
