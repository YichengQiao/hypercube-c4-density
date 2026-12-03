"""Exact edge variables. Extra consequences of the phase73 conditional facet bounds."""
import argparse,itertools,json,importlib.util
from pathlib import Path
D=Path(__file__).resolve().parent
ref=D.parent/'phase72/decision.py'
spec=importlib.util.spec_from_file_location('prior72',ref)
prev=importlib.util.module_from_spec(spec)
spec.loader.exec_module(prev)
lib=prev.old.old
def counter(top,cs,bits,k):
    with lib.ITotalizer(lits=bits,ubound=k-1,top_id=top)as t:
        cs.extend(t.cnf.clauses)
        return t.top_id,t.rhs[:k]
def gate(n,cs,trigger,others,parts,m,z):
    n,q=counter(n,cs,[-u for u in others],len(others)+1-m)
    cs.append([-trigger,-q[-1]])
    for part in parts:
        n,a=counter(n,cs,part,len(part)+1-z)
        cs.append([-trigger,-q[-2],-a[-1]])
    return n
def cases():
    pred,_,cs,edges,cols,fs=next(prev.cases())
    assert pred==json.loads((ref.parent/'decision.json').read_bytes())['cases'][0]['formula']
    n=pred['variables']
    def part(v,j,t):return [e for e in v if (edges[e-1][0]>>j)&1==t]
    for i,s in itertools.product(range(1,8),range(2)):
        h=part(cols[0],i,s)
        n,t=counter(n,cs,h,51)
        for j in range(1,8):
            if i!=j:
                n=gate(n,cs,t[-1],part(cols[j],i,s),[part(h,j,k)for k in range(2)],37,5)
    raw=lib.model.dimacs(n,cs)
    info=dict(twelve_axes=0,variables=n,clauses=len(cs),bytes=len(raw),sha256=prev.old.sha(raw),
              parent_sha256=pred['sha256'],conditional_pairs=84,controls=256)
    yield info,raw,cs,edges,cols,fs
def check():
    cs=[]
    n,a=counter(8,cs,[1,2,3,4],2)
    gate(n,cs,a[-1],[5,6,7,8],[[1,2],[3,4]],2,1)
    with lib.Solver(name='glucose4',bootstrap_with=cs)as solver:
        for bits in itertools.product(range(2),repeat=8):
            x=sum(bits[:4]);y=sum(bits[4:])
            ok=x<2 or y>2 or (y==2 and max(sum(bits[:2]),sum(bits[2:4]))<=1)
            assert solver.solve(assumptions=[i if v else -i for i,v in enumerate(bits,1)])==ok
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true')
    p.add_argument('--emit',type=Path)
    check();prev.old.D=D;prev.old.cases=cases
    prev.old.run(p.parse_args())
