from ledger import *
import local
def compile(d):local.build(d,'joint')

def feed(d,ids):
 eligible,order,rows=calc(d)
 book=list(order[0][0]);index={u:i for i,u in enumerate(book)}
 far=[r for r,m in json.load(gzip.open(D.parents[1]/'phase84/spectrum/exact.json.gz'))['5']for _ in m]
 fields=list(data())
 with (d/'trial').open('w')as f:
    print(len(book),file=f)
    for u in book:print(*u,file=f)
    for k in ids:
        print(k,file=f)
        for v in fields[k]:print(*v,file=f)
        r=far[k]
        for a in (0,1):
            for b in (0,1):
                w=r[a]|r[a+6]<<32
                print(sum((w>>(2*x+b)&1)<<x for x in range(32)),file=f)
        print(len(rows[k]),file=f)
        for j in rows[k]:
            u=eligible[j][:4];C=eligible[j][-1]
            print(j,*(index[v]for v in u),*(w[x]for w,x in zip(order[k],u)),38-C[1],38-C[0],40-C[3],40-C[2],file=f)
 return rows
if __name__=='__main__':
 d=Path(sys.argv[1])
 if sys.argv[2]=='prep':compile(d)
 else:feed(d,range(*map(int,sys.argv[2:])))
