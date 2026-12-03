"""Bounded full-A search after adding the proved single- and two-coordinate cuts."""
import argparse,hashlib,gzip,itertools,json,resource,sys,time
from pathlib import Path
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase56/decision-a'))
import model
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');a=p.parse_args()
    raw=gzip.decompress((model.HERE/'type-a.cnf.gz').read_bytes())
    lines=raw.splitlines();n=int(lines[0].split()[2]);cs=[list(map(int,l.split()[:-1])) for l in lines[1:]]
    edges,cols,sqs=model.cube(8);assert len(edges)==1024 and len(sqs)==1792
    def band(v,lo,hi):
        nonlocal n
        assert len(v)==64
        for lits,threshold in ((v,hi),([-x for x in v],64-lo)):
            c=CardEnc.atmost(lits,threshold,top_id=n,encoding=EncType.totalizer);n=max(c.nv,n);cs.extend(c.clauses)
    for d in range(1,8):
        v=[e for e in cols[0] if not(edges[e-1][0]>>d&1)]
        band(v,36,52)
    for i,j in itertools.combinations(range(1,8),2):
        v=[e for e in cols[0] if not((edges[e-1][0]>>i ^ edges[e-1][0]>>j)&1)]
        band(v,33,55)
    stamp=dict(variables=n,clauses=len(cs),hash=hashlib.sha256(model.dimacs(n,cs)).hexdigest(),
        original_sha=hashlib.sha256(raw).hexdigest(),facet_bands=7,parity_bands=21)
    f=D/'adecision.json'
    if not a.record:
        assert stamp==json.loads(f.read_bytes())['encoding'];print(stamp);return
    trials=[]
    for name in ['cadical195','glucose4']:
        t=time.process_time();wall=time.monotonic()
        with Solver(name=name,bootstrap_with=cs,with_proof=True) as s:
            s.conf_budget(90000);ok=s.solve_limited()
            trials.append(dict(solver=name,budget_conflicts=90000,answer='UNKNOWN' if ok is None else 'SAT' if ok else 'UNSAT',
                cpu_s=round(time.process_time()-t,3),wall_s=round(time.monotonic()-wall,3),stats=s.accum_stats()))
            if ok is True:
                pos=set(s.get_model());es=[e for j,e in enumerate(edges,1) if j in pos]
                assert len(es)==683 and all(any(v not in pos for v in q) for q in sqs)
                (D/'683-witness.json').write_text(json.dumps(es));break
            if ok is False:
                (D/'A-result.drat.gz').write_bytes(gzip.compress(('\n'.join(s.get_proof())+'\n').encode(),mtime=0));break
    f.write_text(json.dumps(dict(encoding=stamp,trials=trials,peak_process_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n');print(stamp,trials,flush=True)
if __name__=='__main__':main()
