"""Physical A model augmented by the exact six-cube capacity on twenty-one cuts."""
import argparse, gzip, hashlib, itertools, json, resource, sys, time
from pathlib import Path
from pysat.card import ITotalizer
from pysat.solvers import Solver
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase56/decision-a'))
import model

C=(80,85,90,95,100,101,104,107,108,109,110,111,112)
def boxes():
    forbidden={v for v in itertools.product(range(13),repeat=4) if sum(C[k] for k in v)<425}
    big=sorted(v for v in forbidden if all(v[:j]+(v[j]+1,)+v[j+1:] not in forbidden for j in range(4) if v[j]<12))
    covered=set()
    for v in big:covered.update(itertools.product(*(range(k+1) for k in v)))
    assert covered==forbidden
    return big,len(forbidden)

def build(sharp=False):
    edges,cols,squares=model.cube(8);raw=gzip.decompress((model.HERE/'type-a.cnf.gz').read_bytes())
    lines=raw.splitlines();n=int(lines[0].split()[2])
    cs=[list(map(int,l.split()[:-1])) for l in lines[1:]];big,forbidden=boxes()
    assert len(edges)==1024 and len(squares)==1792 and len(cols[0])==128
    for i,j in itertools.combinations(range(1,8),2):
        counts=[]
        for a,b in itertools.product(range(2),repeat=2):
            selected=[v for v in cols[0] if (edges[v-1][0]>>i)&1==a and (edges[v-1][0]>>j)&1==b]
            assert len(selected)==32
            with ITotalizer(lits=selected,ubound=31,top_id=n) as total:
                n=total.top_id;cs.extend(total.cnf.clauses);counts.append(list(total.rhs))
        for v in big:
            cs.append([-counts[q][31-k] for q,k in enumerate(v) if k<12])
        if sharp:
            # Every cell has >=3 holes. A pair of twelve-hole sides has 4 or 5 in common.
            for q in range(4):
                cs.append([-counts[q][29]])
                cs.append([-counts[q][28],-counts[q^1][22],-counts[q^2][22]])
    info=dict(physical_edges=len(edges),physical_squares=len(squares),two_axis_cuts=21,
              rejected_truncated_tuples=forbidden,maximal_boxes=len(big),variables=n,clauses=len(cs),
              original_sha=hashlib.sha256(raw).hexdigest(),cnf_sha=hashlib.sha256(model.dimacs(n,cs)).hexdigest())
    return info,cs,edges,cols,squares

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--sharp',action='store_true');a=ap.parse_args()
    start=time.process_time();info,cs,edges,cols,squares=build(a.sharp);dest=D/('sharp_a.json' if a.sharp else 'full_a.json')
    if not a.record:
        assert json.loads(dest.read_bytes())['encoding']==info;print(info);return
    logs=[]
    for name in ('cadical195','glucose4'):
        t=time.process_time()
        with Solver(name=name,bootstrap_with=cs,with_proof=True) as sol:
            sol.conf_budget(50000);answer=sol.solve_limited()
            item=dict(solver=name,conflict_request=50000,statistics=sol.accum_stats(),cpu_s=round(time.process_time()-t,3),
                      answer='UNKNOWN' if answer is None else 'SAT' if answer else 'UNSAT')
            logs.append(item)
            if answer is True:
                keep=set(sol.get_model())
                assert [sum(v in keep for v in col) for col in cols]==[88]+[85]*7
                assert all(not all(v in keep for v in square) for square in squares)
                (D/'683-witness.json').write_text(json.dumps([list(e) for v,e in enumerate(edges,1) if v in keep]));break
            if answer is False:
                (D/('sharp_a.drat.gz' if a.sharp else 'full_a.drat.gz')).write_bytes(gzip.compress(('\n'.join(sol.get_proof())+'\n').encode(),mtime=0));break
    res=dict(encoding=info,runs=logs,cpu_s=round(time.process_time()-start,3),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    dest.write_text(json.dumps(res,indent=1)+'\n');print(info,logs,flush=True)
if __name__=='__main__':main()
