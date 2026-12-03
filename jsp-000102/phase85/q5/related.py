"""Run after other.py. Class 52 additionally assumes exclusion of class 51."""
from one import *
from neighbors import graph
def check(d,k,record=False,summary=False):
 assert k in (51,52)
 g=graph()
 assert g[51]^g[69]==g[52]^g[70]==3072
 assert g[69]&~g[51]==g[70]&~g[52]==2048
 assert g[51]&~g[52]==1<<(384+20)
 assert sum(z%(1<<384)==g[51]%(1<<384)for z in g)==2
 f=D/f'class{k}.json.gz'
 if not record:
    obj=json.load(gzip.open(D/'tables.json.gz'))
    for p in files:(d/p).write_text(obj[p])
    prepare(d,k)
    frozen=json.load(gzip.open(f))
    if not summary:local.build(d,'alt')
 raw=(d/(f'specimen{k}'if record else 'specimen')).read_bytes()
 lines=raw.splitlines();head=11+int(lines[0])
 assert int(lines[head-1])=={51:2093,52:2216}[k]
 spec=[int(l.split()[0])for l in lines[head:]]
 src=gzip.decompress((D/'remaining.txt.gz').read_bytes()).splitlines()
 assert spec==list(map(int,src[k].split()[1:]))
 if summary:rows=frozen['rows']
 else:
    b=(d/f'out{k}').read_bytes() if record else sp.run([d/'alt','2','100000000','seal'],input=raw,stdout=sp.PIPE,check=True).stdout
    rows=[list(map(int,r.split()))for r in b.splitlines()]
 assert [i for i,n,s,w in rows]==spec
 assert all(n==4 and w==0 and s<=100000000 for i,n,s,w in rows)
 out=dict(input_sha=digest(raw),rows=rows)
 if record:f.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
 else:assert out==frozen
 banned=[69,70,51]+([52]if k==52 else [])
 survivors=[[int(t)for t in r.split()[1:]]for i,r in enumerate(src)if i not in banned]
 print('closed',len(rows),'steps',sum(r[2]for r in rows),'max',max(r[2]for r in rows))
 print('left',len(survivors),sum(map(len,survivors)),len(set(it.chain.from_iterable(survivors))))
if __name__=='__main__':
 if not __debug__:raise ValueError
 k=int(sys.argv[1])
 if '--record'in sys.argv:check(Path(sys.argv[2]),k,True)
 else:
    with TemporaryDirectory()as td:check(Path(td),k,summary='--summary'in sys.argv)
