"""Recheck far class 69 and its complete seven-stage native refutation."""
from one import *
stages=[('alter',1,1200000,'specimen'),('seals',1,1400000,'rem1'),('sealsB',1,8000000,'rem1B'),
        ('sealsC',1,50000000,'rem1C'),('last2',2,1500000,'rem2'),('last2B',2,38000000,'rem2B'),
        ('last2C',2,400000000,'rem2C')]
def check(d,record=False,summary=False):
 if not record:
    obj=json.load(gzip.open(D/'tables.json.gz'))
    for p in files:(d/p).write_text(obj[p])
    prepare(d,69)
    frozen=json.load(gzip.open(D/'class69.json.gz'))
    if not summary:local.build(d,'alt')
 lines=(d/'specimen').read_text().splitlines()
 m=11+int(lines[0]);header=lines[:m-1]
 assert int(lines[m-1])==2086
 spec={int(l.split()[0]):l for l in lines[m:]}
 assert list(spec)==list(map(int,gzip.decompress((D/'remaining.txt.gz').read_bytes()).splitlines()[69].split()[1:]))
 todo=set(spec);out={};Q={};done=set()
 for i,(name,gap,budget,source) in enumerate(stages):
    if i==4:todo=Q[3]
    data=('\n'.join(header+[str(len(todo))]+[v for k,v in spec.items()if k in todo])+'\n').encode()
    if record:assert data==(d/source).read_bytes()
    if not summary:
       if record:b=(d/name).read_bytes()
       else:b=sp.run([d/'alt',str(gap),str(budget)]+(['seal']if i else []),input=data,stdout=sp.PIPE,check=True).stdout
       rows=[list(map(int,r.split()))for r in b.splitlines()]
    else:rows=frozen[name]['rows']
    assert [k for k,n,s,w in rows]==sorted(todo)
    assert all(w in [0,1,2] and (s>budget)==(w==2)for k,n,s,w in rows)
    out[name]=dict(input_sha=digest(data),rows=rows)
    print(name,len(rows),Counter((n,w)for k,n,s,w in rows),sum(s for k,n,s,w in rows),flush=True)
    if not record:assert out[name]==frozen[name]
    for k,n,s,w in rows:
       if w==0:
         assert k not in done
         done.add(k)
    if not i:
        Q={l:{k for k,n,s,w in rows if w and n==l} for l in (3,4)}
        todo=Q[4]
    else:todo={k for k,n,s,w in rows if w}
    if i in (3,6):assert not todo
 assert done==set(spec)
 if record:(D/'class69.json.gz').write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
if __name__=='__main__':
 if not __debug__:raise ValueError
 if '--record'in sys.argv:check(Path(sys.argv[1]),True)
 else:
    with TemporaryDirectory()as td:check(Path(td),summary='--summary'in sys.argv)
