"""Decode on vertices, independently of pilot.chart and the C++ operations."""
from components import *
def cells(g,reverse):
    cols=[[0]*5 for _ in range(4)];links=[0]*4
    order=[0,2,1,3,4,5,6]if reverse else list(range(7))
    for v in range(128):
        moved=sum((v>>a&1)<<p for a,p in enumerate(order))
        for a,p in enumerate(order):
            if v>>a&1:continue
            pos=(v&((1<<a)-1))+(v>>(a+1)<<a)
            if not g>>(64*a+pos)&1:continue
            if p<2:
                k=2*p+((moved>>(1-p))&1)
                links[k]|=1<<(moved>>2)
            else:
                addr=(moved&((1<<p)-1))+(moved>>(p+1)<<p)
                cols[moved&3][p-2]|=1<<(addr>>2)
    return list(map(tuple,cols)),links
def check():
    F=roots()
    assert len(F)==len(set(F))==281
    def e(v,a):return 64*a + (v%(1<<a)) + (v>>(a+1)<<a)
    squares=[]
    for i,j in itertools.combinations(range(7),2):
        for x in range(128):
           if ((x>>i|x>>j)&1):continue
           squares.append(sum(1<<z for z in [e(x,i),e(x,j),e(x^1<<j,i),e(x^1<<i,j)]))
    assert len(squares)==672 and all(m.bit_count()==4 for m in squares)
    assert all(g&m!=m for g in F for m in squares)
    z=json.load(gzip.open(HERE/'prices.json.gz'))['roots']
    rows=iter(z.splitlines());out=[]
    for ids,n,h,valid in partition():
        assert all(h&F[t]==h for t in ids)
        for s in [False]:
            c,l=cells(h,s)
            assert (c,l)==old.chart(swap(h)if s else h)
            for f in c:
                r=list(map(int,next(rows).split()))
                p=r[5:10]
                assert sorted(p)==list(range(5)) and p[4]==4 and r[10]<32
                mark=[0]*5
                for v in range(32):
                    y=r[10]^sum((v>>j&1)<<a for j,a in enumerate(p))
                    for i,a in enumerate(p):
                        if (v>>i)&1:continue
                        k=v%(1<<i)+(v>>(i+1)<<i)
                        if (f[i]>>k)&1:
                            z=y%(1<<a)+(y>>(a+1)<<a)
                            mark[a]|=1<<z
                assert mark==r[:5]
                out.append(tuple(mark))
    assert next(rows,None)==None and len(out)==432 and len(set(out))==305
    return min(sum(v.bit_count()for v in p)for p in out)
if __name__=='__main__':print('minimum common chamber edges',check())
