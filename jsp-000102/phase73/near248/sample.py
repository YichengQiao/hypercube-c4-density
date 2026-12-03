from collect import *
from multiple import formula
from find import audit
from pysat.solvers import Solver
pairs=[(x+z,x+z+(1<<i))for x in range(64)for i in range(6)if not x>>i&1 for z in (0,64)]
def guard(h,qs):
    n,c,flags=formula(h,qs,248)
    ls={x:[]for x in range(64)if h>>x&1}
    for i,(x,y) in enumerate(pairs[::2]):
        if (x in ls)==(y in ls):continue
        n+=1;c.extend([[-n,2*i+1],[-n,2*i+2]])
        ls[x if x in ls else y].append(n)
    c.extend(ls.values())
    return n,c,flags
def run():
    t=cpu();s0=json.loads((D/'witness.json').read_bytes())['checked']
    h=sum(1<<x for x in s0['holes']);n,c,f=guard(h,[s0['columns'][:6]])
    E={tuple(map(int,z.split()))for z in (D/'q7.edges').read_text().splitlines()}
    with Solver(name='cadical195',bootstrap_with=c)as s:
        assert s.solve([k+1 if p in E else -k-1 for k,p in enumerate(pairs)])
    base=collections.defaultdict(set)
    for t0 in (37,38):
        for m,_,*v in read(D/f'near{t0}.json.gz')['checked']['rows']:
            base[m].add(tuple(v))
    domain=sorted(base)
    print('domain',len(domain))
    stats=[];rec='--record'in sys.argv;dest=D/'sample.json.gz'
    if not rec:old=read(dest)['checked']
    with tempfile.TemporaryDirectory()as d:
        d=Path(d);src=J.parent/'proof/q6_recheck/drat-trim.c'
        (d/'trim.c').write_text(src.read_text().replace('#define BIGINIT     1000000','#define BIGINIT     16000'))
        subprocess.run(['gcc','-O2',d/'trim.c','-o',d/'cc'],capture_output=True,check=True)
        for i,m in enumerate(domain[::7]):
            qs=sorted(base[m]);n,c,flags=guard(m,qs)
            doc=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in c)).encode()
            with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
                s.conf_budget(1200);u=s.solve_limited()
                if u is False:
                    proof=('\n'.join(s.get_proof())+'\n').encode()
                    (d/'d').write_bytes(doc);(d/'p').write_bytes(proof)
                    r=subprocess.run([d/'cc','d','p'],cwd=d,capture_output=True,check=True)
                    assert b's VERIFIED'in r.stdout
                    body=sha(proof)
                elif u:
                    z=set(s.get_model());ids=[k for k in range(384)if k+1 in z]
                    G=[pairs[k]for k in ids]+[(x,64+x)for x in range(64)if not m>>x&1]
                    pix=''.join(f'{x} {y}\n'for x,y in sorted(G)).encode()
                    a=audit(pix);assert min(a['blocks'])>=1 and a['edges']==299 and tuple(a['columns'][:6])in qs
                    body=hex(sum(1<<k for k in ids))
                else:body=None
                stats.append([hex(m),len(qs),sha(doc),u,body])
    print(collections.Counter(x[3]for x in stats),cpu()-t)
    if rec:dest.write_bytes(gzip.compress(json.dumps(dict(checked=stats,cpu_s=cpu()-t)).encode(),mtime=0))
    else:assert old==stats
if __name__=='__main__':run()
