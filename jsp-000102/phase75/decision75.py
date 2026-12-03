"""A after Hall normalization, followed by the two universal facet bounds."""
from pathlib import Path
import importlib.util,json,itertools,sys,argparse
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D/'global'))
from forest import model,build
spec=importlib.util.spec_from_file_location('runner71',D.parent/'phase71/decision.py')
runner=importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
def mismatch(word,n):
    assert 0<=n<1<<len(word)
    return [-lit for lit, in model.pins([word],[n])]
def exclude(counter,h,p,others,weight,peak,small):
    a=mismatch(counter.add(h),weight)
    b=mismatch(counter.add(p),peak)
    for col in others:
        c=counter.add(col)
        for n in range(small):counter.clauses.append(a+mismatch(c,n))
        counter.clauses.append(a+b+mismatch(c,small))
def control():
    from pysat.solvers import Solver
    c=model.Counter(10)
    exclude(c,range(1,5),range(5,11),[range(5,8),range(8,11)],3,4,1)
    with Solver(name='g4',bootstrap_with=c.clauses)as s:
        for a in itertools.product((False,True),repeat=10):
            ok=sum(a[:4])!=3 or min(sum(a[4:7]),sum(a[7:]))>=1+int(sum(a[4:])==4)
            assert s.solve(assumptions=[i if v else -i for i,v in enumerate(a,1)])==ok
def cases():
    e,cols,f=model.cube(8)
    n,cs=build(8,model.PROFILE)
    base=runner.sha(model.dimacs(n,cs))
    ctr=model.Counter(n)
    for i,side in itertools.product(range(1,8),range(2)):
        def get(j):return [x for x in cols[j]if e[x-1][0]>>i&1==side]
        rows=[get(j)for j in range(1,8)if j!=i]
        exclude(ctr,get(0),sum(rows,[]),rows,51,248,38)
    cs.extend(ctr.clauses)
    raw=model.dimacs(ctr.top,cs)
    info=dict(twelve_axes=0,variables=ctr.top,clauses=len(cs),bytes=len(raw),sha256=runner.sha(raw),
              parent_sha256=base,conditions=84,gate_tests=1024)
    yield info,raw,cs,e,cols,f
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true')
    p.add_argument('--emit',type=Path)
    control();runner.D=D;runner.cases=cases;runner.run(p.parse_args())
