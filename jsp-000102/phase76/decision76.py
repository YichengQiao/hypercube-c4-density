"""Profile A, strict Hall normalization and six mixed heavy pairs per ordinary axis."""
import sys,argparse,itertools
from pathlib import Path
from pysat.card import CardEnc
from pysat.solvers import Solver
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase75'))
from decision75 import model,runner,build
def mixed(n,cs,pairs,k):
    ys=[]
    for x,y in pairs:
        n+=1;ys.append(n)
        cs.extend([[-n,x,y],[-n,-x,-y]])
    extra=CardEnc.atleast(ys,k,top_id=n,encoding=1)
    cs.extend(extra.clauses)
    return max(n,extra.nv)
def check():
    for k in range(1,5):
        cs=[];mixed(8,cs,[(i,i+4)for i in range(1,5)],k)
        with Solver(name='g4',bootstrap_with=cs) as s:
            for a in itertools.product([False,True],repeat=8):
                expect=sum(a[i]!=a[i+4]for i in range(4))>=k
                assert s.solve(assumptions=[i if b else -i for i,b in enumerate(a,1)])==expect
def cases():
    ed,c,fs=model.cube(8)
    assert len(ed)==1024 and len(fs)==1792
    n,cs=build(8,model.PROFILE)
    base=runner.sha(model.dimacs(n,cs))
    ids={ed[x-1][0]:x for x in c[0]}
    for i in range(1,8):
        pairs=[(x,ids[u^(1<<i)])for u,x in ids.items()if not (u>>i&1)]
        assert len(pairs)==64 and len(set(sum((list(p)for p in pairs),[])))==128
        n=mixed(n,cs,pairs,6)
    b=model.dimacs(n,cs)
    yield dict(twelve_axes=0,variables=n,clauses=len(cs),bytes=len(b),sha256=runner.sha(b),
               parent_sha256=base,gate_tests=1024,mixed_pair_floor=6),b,cs,ed,c,fs
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--record',action='store_true')
    a.add_argument('--emit',type=Path)
    check();runner.D=D;runner.cases=cases;runner.run(a.parse_args())
