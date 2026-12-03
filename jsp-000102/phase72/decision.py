"""Profile A after the twelve-hole exclusion, with local saturation on 51-edge sides."""
from pathlib import Path
import importlib.util,argparse,json,itertools
D=Path(__file__).resolve().parent
ref=D.parent/'phase71/decision.py'
spec=importlib.util.spec_from_file_location('previous71',ref)
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
parent_cases=old.cases
def gate(n,cs,bits,squares,at):
    with old.old.ITotalizer(lits=bits,ubound=at-1,top_id=n)as th:
        n=th.top_id
        cs.extend(th.cnf.clauses)
        full=th.rhs[at-1]
    for e in bits:
        block=[-full,e]
        for face in squares[e]:
            n+=1
            block.append(n)
            cs.extend([[-n,b]for b in face if b!=e])
        cs.append(block)
    return n
def cases():
    pred,_,cs,edges,cols,fs=next(parent_cases())
    assert pred==json.loads((ref.parent/'decision.json').read_bytes())['cases'][0]['formula']
    n=pred['variables']
    for cut in range(1,8):
        for s in (0,1):
            bits=[e for e in cols[0] if edges[e-1][0]>>cut&1==s]
            incidence={e:[]for e in bits}
            for f in fs:
                if all(u>>cut&1==s for e in f for u in edges[e-1]):
                    for e in f:
                        if e in incidence:incidence[e].append(f)
            assert len(bits)==64 and all(len(v)==6 for v in incidence.values())
            n=gate(n,cs,bits,incidence,51)
    raw=old.old.model.dimacs(n,cs)
    info=dict(twelve_axes=0,variables=n,clauses=len(cs),bytes=len(raw),sha256=old.sha(raw),
              parent_sha256=pred['sha256'],maximality_gates=896,square_controls=16)
    yield info,raw,cs,edges,cols,fs
def check():
    # One two-cube, designated opposite edges 1 and 2; one selected triggers maximality.
    cs=[[-1,-2,-3,-4]]
    gate(4,cs,[1,2],{e:[[1,2,3,4]]for e in [1,2]},1)
    with old.old.Solver(name='glucose4',bootstrap_with=cs)as solver:
        for bits in itertools.product(range(2),repeat=4):
            a,b,c,d=bits
            expected=not all(bits) and (a==b or bool(c and d))
            assert solver.solve(assumptions=[i if v else -i for i,v in enumerate(bits,1)])==expected
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true')
    p.add_argument('--emit',type=Path)
    check()
    old.D=D;old.cases=cases
    old.run(p.parse_args())
