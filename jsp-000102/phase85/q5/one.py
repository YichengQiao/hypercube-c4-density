from verify import *
def prepare(d,k,idx=None):
 mode,order,_=ledger.calc(d)
 src=gzip.decompress((D/'remaining.txt.gz').read_bytes()).splitlines()[k]
 ix=list(map(int,src.split()[1:]))if idx is None else idx
 book=list(order[0][0]);m={p:i for i,p in enumerate(book)}
 far=[r for r,m in json.load(gzip.open(D.parents[1]/'phase84/spectrum/exact.json.gz'))['5']for _ in m]
 with (d/'specimen').open('w')as f:
    print(len(book),file=f)
    for r in book:print(*r,file=f)
    print(k,file=f)
    for r in list(data())[k]:print(*r,file=f)
    r=far[k]
    for a in (0,1):
        for b in (0,1):
            w=r[a]|r[a+6]<<32
            print(sum((w>>(2*x+b)&1)<<x for x in range(32)),file=f)
    print(len(ix),file=f)
    for i in ix:
        u=mode[i][:4]
        print(i,*(m[v]for v in u),*(w[x]for w,x in zip(order[k],u)),*mode[i][-1],file=f)
