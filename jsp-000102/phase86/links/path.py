"""Process a frozen phase-85 component with a three-chamber cap."""
from links import *
def withpath():
 s=source().decode()
 s=s.replace('struct Case{','struct Case{int hi=99;')
 s=s.replace('small.clear();seen.clear();',(HERE/'three.inc').read_text()+'\nsmall.clear();seen.clear();')
 s=s.replace('cp[k]=t.L[k]+y;', 'cp[k]=t.L[k]+y;if(eps[t.n[k]]==2&&cp[k]>t.hi)break;')
 return s.encode()
def select(code):
 return next(x['component']for x in json.loads((HERE/'components.json').read_text())if x['component'][0]==code)
def main(d,code,cap,secs,summary):
 t=old.cpu()
 ids=select(code);old.IDS=tuple(ids)
 assert len(ids)==4
 head,rows,m=old.start(d)
 s=withpath()
 if not summary:old.compile(d,s)
 status={}; used=0
 for k in range(5):
    ix=[j for j in rows if (0 if max(m[j][5])==1 else 1+m[j][5].index(2))==k]
    path=HERE/('p%d-%d.json.gz'%(code,k))
    if summary:out=json.load(gzip.open(path))
    else:
        budget=max(1,int(secs+t-old.cpu())) if '--record' in sys.argv else 600
        out=old.measure(d,head,rows,ix,cap,budget,k)
        out['checked']['source_sha256']=hashlib.sha256(s).hexdigest()
        out['cumulative_cpu']=old.cpu()-t
        old.save(path,out)
    z=out['checked']; used=out['cumulative_cpu']
    raw=' '.join(map(str,[*head,len(ix),*old.it.chain.from_iterable(rows[j]for j in ix)]))
    assert z['input_sha256']==hashlib.sha256(raw.encode()).hexdigest()
    assert z['source_sha256']==hashlib.sha256(s).hexdigest()
    assert z['rc']==0 and [r[0]for r in z['rows']]==ix and z['limit']==cap
    for j,a,b,n,q in z['rows']:
        assert j not in status
        if q==0:assert n<=z['limit']
        status[j]=q
    print(k,len(ix),sum(r[3]for r in z['rows']),max(r[3]for r in z['rows']),sum(r[1]for r in z['rows']),sum(r[2]for r in z['rows']),z['bank'],flush=True)
 assert set(status)==set(rows)
 print(ids,'cpu',used,'open',[(j,v)for j,v in status.items()if v])
 return status
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:
    main(Path(d),int(sys.argv[1]),75000000,int(sys.argv[2])if '--record'in sys.argv else 600,'--summary'in sys.argv)
