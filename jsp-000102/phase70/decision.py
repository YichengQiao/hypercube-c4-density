"""Two exhaustive A cases, modulo signed permutations of the light axes."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import resource
import sys
import time

D = Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69/quadrants'))
from full_a import ITotalizer, Solver, build, model


def cases():
    for mark in [0,1]:
        info,cs,edges,cols,squares=build(True)
        n=info['variables']
        for j in range(1,8):
            for sign in range(2):
                bits=[i for i in cols[0] if (edges[i-1][0]>>j)&1==sign]
                assert len(bits)==64
                limit=51
                if mark and j==1:
                    limit=52 if sign==0 else 36
                with ITotalizer(lits=bits,ubound=limit,top_id=n) as th:
                    n=th.top_id
                    cs.extend(th.cnf.clauses)
                    cs.append([-th.rhs[limit]])
        digest=hashlib.sha256(model.dimacs(n,cs)).hexdigest()
        yield dict(twelve_axes=mark,n=n,clauses=len(cs),sha=digest),cs,edges,cols,squares


def run(record):
    path=D/'decision.json'
    items=[]
    prior=None if record else json.loads(path.read_bytes())
    for row,cs,edges,cols,squares in cases():
        mark=row['twelve_axes']
        if not record:
            assert row==prior[mark]['formula']
            continue
        jobs=[]
        for name in ('cadical195','glucose4'):
            start=time.process_time()
            with Solver(name=name,bootstrap_with=cs,with_proof=True) as s:
                s.conf_budget(55000)
                answer=s.solve_limited()
                state={None:'UNKNOWN',True:'SAT',False:'UNSAT'}[answer]
                jobs.append(dict(solver=name,requested_conflicts=55000,answer=state,
                                 cpu_s=round(time.process_time()-start,3),stats=s.accum_stats()))
                if answer:
                    v=set(s.get_model())
                    assert [sum(i in v for i in c)for c in cols]==[88]+[85]*7
                    assert not any(set(f)<=v for f in squares)
                    graph=[e for i,e in enumerate(edges,1) if i in v]
                    (D/'witness683.json').write_text(json.dumps(graph))
                    break
                if answer is False:
                    raw=('\n'.join(s.get_proof())+'\n').encode()
                    (D/f'case{mark}.drat.gz').write_bytes(gzip.compress(raw,mtime=0))
                    break
        print(row,jobs,flush=True)
        items.append(dict(formula=row,jobs=jobs,peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
        if answer:
            break
    if record:
        path.write_text(json.dumps(items,indent=1)+'\n')


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--record',action='store_true')
    run(ap.parse_args().record)
