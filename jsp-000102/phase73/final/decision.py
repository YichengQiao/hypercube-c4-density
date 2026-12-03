"""Use both the size-248 exclusion and the 6+7 conclusion at size 37."""
from pathlib import Path
import importlib.util,argparse,json,itertools
D=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('facet73',D.parent/'decision.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
def add(n,cs,trigger,full,other,parts,m,z):
    n,q=a.counter(n,cs,[-u for u in other],len(other)+1-m)
    cs.extend([[-trigger,-q[-1]],[-trigger,-q[-2],-full]])
    for part in parts:
        n,t=a.counter(n,cs,part,len(part)+1-z)
        cs.append([-trigger,-q[-2],-t[-1]])
    return n
def cases():
    pred,_,cs,edges,cols,fs=next(a.prev.cases())
    assert pred==json.loads((a.ref.parent/'decision.json').read_bytes())['cases'][0]['formula']
    n=pred['variables']
    def part(xs,i,t):return [u for u in xs if edges[u-1][0]>>i&1==t]
    for i,t in itertools.product(range(1,8),range(2)):
        h=part(cols[0],i,t)
        js={j:part(cols[j],i,t)for j in range(1,8)if j!=i}
        n,k=a.counter(n,cs,h,51)
        n,p=a.counter(n,cs,sum(js.values(),[]),248)
        for j,w in js.items():
            n=add(n,cs,k[-1],p[-1],w,[part(h,j,z)for z in [0,1]],37,6)
    raw=a.lib.model.dimacs(n,cs)
    info=dict(twelve_axes=0,variables=n,clauses=len(cs),bytes=len(raw),sha256=a.prev.old.sha(raw),
              parent_sha256=pred['sha256'],conditional_pairs=84,controls=1024)
    yield info,raw,cs,edges,cols,fs
def check():
    cs=[];n,h=a.counter(10,cs,[1,2,3,4],2)
    n,p=a.counter(n,cs,[5,6,7,8,9,10],4)
    add(n,cs,h[-1],p[-1],[5,6,7,8],[[1,2],[3,4]],2,1)
    with a.lib.Solver(name='glucose4',bootstrap_with=cs)as solver:
        for b in itertools.product(range(2),repeat=10):
            v=sum(b[4:8])
            ok=sum(b[:4])<2 or v>2 or (v==2 and sum(b[4:])<4 and max(sum(b[:2]),sum(b[2:4]))<=1)
            assert solver.solve(assumptions=[j if s else -j for j,s in enumerate(b,1)])==ok
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--emit',type=Path)
    p.add_argument('--record',action='store_true')
    check();a.prev.old.D=D;a.prev.old.cases=cases
    a.prev.old.run(p.parse_args())
