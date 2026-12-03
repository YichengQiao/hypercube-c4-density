from ledger import *
import resource
paths=['price-0-500.json.gz','price-500-32269.json.gz']
def survivors():
    return {h:[tuple(q)for q in keep]for name in paths for h,proof,keep in read(D/name)['checked']if keep}
def run():
    start=cpu()
    raw=remaining()
    groups={}
    keys=sorted(raw);seen=[];st=collections.Counter()
    with tempfile.TemporaryDirectory()as t:
        d=Path(t);z=d/'check'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'audit.cpp','-o',z],check=True)
        with (d/'data').open('w')as f:
            f.write((J/'phase63/transfer/caps.txt').read_text().strip()+'\n')
            for name in paths:
                for h,proof,keep in read(D/name)['checked']:
                    gs={tuple(v)for v in keep};assert len(gs)==len(keep) and gs<=raw[h]
                    seen.append(h)
                    if keep:
                        groups[h]=gs;st.update(min(v)for v in keep)
                    print(h,len(raw[h]),len(proof),file=f)
                    for q in sorted(raw[h]):print(*q,int(q in gs),file=f)
                    for p in proof:print(len(p),*itertools.chain.from_iterable(p),file=f)
        assert keys==seen
        with (d/'data').open('r')as f:result=[int(k)for k in subprocess.check_output(z,stdin=f,text=True).split()]
        digest=sha((d/'data').read_bytes())
    assert all(tuple(q)in groups[h]for h,*q in json.loads((D/'ledger.json').read_bytes())['checked']['promotable_charts'])
    for h,v,a,b,sp,g in read(D/'odd.json.gz')['checked']['rows']:
        if v!=56:continue
        assert h in groups and any(all(k%2 for k in q)for q in groups[h])
    for name in ['q7.edges','mixed.edges']:
        from find import audit
        r=audit((D/name).read_bytes())
        h,v=canonical(sum(1<<x for x in r['holes']),r['columns'][:6])
        assert v in groups[h]
    summary=dict(counts=result,by_minimum={str(k):v for k,v in sorted(st.items())},
                 audit_sha=digest,bank_sha={k:sha((D/k).read_bytes())for k in paths})
    out=dict(checked=summary,cpu_s=cpu()-start,
             peak_kib=max(resource.getrusage(k).ru_maxrss for k in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    p=D/'audit.json'
    if '--record'in sys.argv:p.write_text(json.dumps(out,indent=2)+'\n')
    else:assert json.loads(p.read_text())['checked']==summary
    print(out)
if __name__=='__main__':run()
