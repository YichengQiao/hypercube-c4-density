from proof import *
from itertools import combinations
def get(path):
    from pysat.solvers import Solver
    out=[]
    for z in [38,40]:
        for line in (path/f'{z}.keep').read_text().splitlines():
            _,m,*ds=map(int,line.split()); n,c=encode(m,ds)
            with Solver(name='cadical195',bootstrap_with=c)as s:
                if not s.solve():continue
                a=s.get_model()[:384]
            edges=[];k=0;rem=ds[:]
            for x in range(64):
                for i in range(6):
                    if x>>i&1:continue
                    for b in (0,64):
                        if a[k]>0 and rem[i]:
                            edges.append([x+b,i]);rem[i]-=1
                        k+=1
                if not m>>x&1:edges.append([x,6])
            out.append([m,ds,edges]);break
    return out
def main():
    file=D/'positive.json'
    if '--record'in sys.argv:file.write_text(json.dumps(get(Path(sys.argv[-1])),separators=(',',':'))+'\n')
    data=json.loads(file.read_text());assert len(data)==2
    for (h,ds,es),z in zip(data,(38,40)):
        edges=set(map(tuple,es))
        assert all(0<=i<7 and 0<=x<128 and not x>>i&1 for x,i in edges)
        assert [sum(j==i for _,j in edges)for i in range(7)]==ds+[52] and ds[-1]==z
        assert len(edges)==len(es)==298
        assert h==sum(1<<x for x in range(64)if (x,6)not in edges)
        assert h.bit_count()==12 and (h%2**32).bit_count()==5
        q=0
        for x in range(128):
            for i,j in combinations(range(7),2):
                if not ((x>>i|x>>j)&1):
                    assert not {(x,i),(x,j),(x^2**j,i),(x^2**i,j)}<=edges;q+=1
        assert q==672
        n=sum(i<5 and not (x&32)for x,i in edges)
        print(ds,n,246-z-n)
if __name__=='__main__':main()
