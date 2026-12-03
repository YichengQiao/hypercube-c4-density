"""Run after finish.py. Completes the second possible marking of the sheet pair."""
from one import *
def check(d,record=False,summary=False):
 forms=[(r,k)for r,ms in json.load(gzip.open(D.parents[1]/'phase84/spectrum/exact.json.gz'))['5']for k in ms]
 r,m=forms[69];s,n=forms[70]
 assert r==s and m==17102867562262475934 and n==17102867562265621662
 assert m&~n==1<<20 and n&~m==1<<22 and sum(x==r for x,z in forms)==2
 if not record:
    obj=json.load(gzip.open(D/'tables.json.gz'))
    for p in files:(d/p).write_text(obj[p])
    prepare(d,70)
    frozen=json.load(gzip.open(D/'class70.json.gz'))
    if not summary:local.build(d,'alt')
 raw=(d/'specimen').read_bytes()
 lines=raw.splitlines();head=11+int(lines[0])
 assert int(lines[head-1])==2220
 spec=[int(l.split()[0])for l in lines[head:]]
 src=gzip.decompress((D/'remaining.txt.gz').read_bytes()).splitlines()
 assert spec==list(map(int,src[70].split()[1:]))
 if summary:rows=frozen['rows']
 else:
    b=(d/'seventy').read_bytes() if record else sp.run([d/'alt','2','120000000','seal'],input=raw,stdout=sp.PIPE,check=True).stdout
    rows=[list(map(int,r.split()))for r in b.splitlines()]
 assert [i for i,n,s,w in rows]==spec
 assert all(n==4 and w==0 and s<=120000000 for i,n,s,w in rows)
 out=dict(input_sha=digest(raw),rows=rows)
 if record:(D/'class70.json.gz').write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
 else:assert out==frozen
 survivors=[[int(t)for t in r.split()[1:]]for i,r in enumerate(src)if i not in (69,70)]
 print('closed',len(rows),'steps',sum(r[2]for r in rows),'max',max(r[2]for r in rows))
 print('left',len(survivors),sum(map(len,survivors)),len(set(it.chain.from_iterable(survivors))))
if __name__=='__main__':
 if not __debug__:raise ValueError
 if '--record'in sys.argv:check(Path(sys.argv[1]),True)
 else:
    with TemporaryDirectory()as td:check(Path(td),summary='--summary'in sys.argv)
