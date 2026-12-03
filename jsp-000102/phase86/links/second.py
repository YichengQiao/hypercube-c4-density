"""Repeat #27/28/41/42 using the same native routine. Shard by gap-two location."""
from links import *
def main(d):
 t=old.cpu()
 old.IDS=(27,28,41,42)
 head,rows,m=old.start(d)
 assert len(rows)==8633
 s=source()
 if '--summary' not in sys.argv:old.compile(d,s)
 status={}
 for k in range(5):
    ix=[j for j in rows if (0 if max(m[j][5])==1 else 1+m[j][5].index(2))==k]
    path=HERE/('second%d.json.gz'%k)
    if '--summary' in sys.argv:out=json.load(gzip.open(path))
    else:
        budget=max(1,int(291+t-old.cpu())) if '--record' in sys.argv else 600
        out=old.measure(d,head,rows,ix,75000000,budget,k)
        out['checked']['source_sha256']=hashlib.sha256(s).hexdigest()
        out['cumulative_cpu']=old.cpu()-t
        old.save(path,out)
    z=out['checked']
    raw=' '.join(map(str,[*head,len(ix),*old.it.chain.from_iterable(rows[j]for j in ix)]))
    assert z['input_sha256']==hashlib.sha256(raw.encode()).hexdigest()
    assert z['source_sha256']==hashlib.sha256(s).hexdigest()
    assert z['rc']==0 and [r[0]for r in z['rows']]==ix and z['limit']==75000000
    for j,a,b,n,q in z['rows']:
        assert j not in status
        if q==0:assert n<=z['limit']
        status[j]=q
    print(len(ix),sum(r[3]for r in z['rows']),max(r[3]for r in z['rows']),sum(r[1]for r in z['rows']),sum(r[2]for r in z['rows']),flush=True)
 assert set(status)==set(rows)
 assert not any(status.values()),[j for j,v in status.items()if v]
 rest=[i for i in range(77)if i not in (*old.IDS,21,22,35,36,51,52,69,70)]
 S=[set(map(int,r.split()[1:]))for i,r in enumerate(gzip.open(old.D/'remaining.txt.gz'))if i in rest]
 F=old.neighbors.graph()
 print('remaining ordinary pairs / far classes / class-array pairs / distinct arrays',
       len({F[i]%(2**384)for i in rest}),len(rest),sum(map(len,S)),len(set.union(*S)))
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
