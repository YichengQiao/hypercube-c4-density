"""Physical terminal of the 12-hole / 249-horizontal-edge Q7 problem."""
import argparse, collections, gzip, hashlib, itertools, json, resource
from pathlib import Path
import subprocess, sys, tempfile, time
P=Path(__file__).resolve().parent; J=P.parents[1]
sys.path.insert(0,str(P.parent/'h11sat'))
from solve import formula,dimacs
def canon(H,ds):
    out=tuple(sorted(ds));answer=2**64
    rows=[x for x in range(64) if H>>x&1]
    for p in itertools.permutations(range(6)):
        if tuple(ds[j] for j in p)!=out:continue
        points=[sum(((x>>j)&1)<<k for k,j in enumerate(p)) for x in rows]
        for t in range(64):
            z=sum(1<<(x^t) for x in points)
            answer=min(answer,z)
    return (answer,out)
def elapsed():
    r=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+r.ru_utime+r.ru_stime
def main():
    from pysat.solvers import Solver
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');a=ap.parse_args()
    clock=time.monotonic();t0=elapsed();bases=collections.Counter()
    source=(P/'full.json.gz').read_bytes()
    for _,H,*ds in json.loads(gzip.decompress(source))['checked']['rows']:bases[canon(int(H),ds)]+=1
    result=[]
    with tempfile.TemporaryDirectory() as td:
        wd=Path(td);checker=wd/'drat-trim';subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',checker],capture_output=True,check=True)
        for j,((H,ds),mult) in enumerate(sorted(bases.items())):
            nv,clauses=formula(H,ds);raw=dimacs(nv,clauses)
            pf=P/f'terminal-{j}.drat.gz'
            if a.record:
                with Solver(name='cadical195',bootstrap_with=clauses,with_proof=True) as solver:
                    solver.conf_budget(10000);ans=solver.solve_limited()
                    if ans is not False:raise AssertionError((j,ans,H,ds))
                    b=('\n'.join(solver.get_proof())+'\n').encode()
                pf.write_bytes(gzip.compress(b,mtime=0))
            b=gzip.decompress(pf.read_bytes());(wd/'f').write_bytes(raw);(wd/'p').write_bytes(b)
            o=subprocess.run([checker,'f','p','-C'],cwd=wd,capture_output=True)
            assert o.returncode==0 and b's VERIFIED' in o.stdout
            result.append(dict(H=hex(H),columns=list(ds),rows=mult,variables=nv,clauses=len(clauses),
                formula_sha=hashlib.sha256(raw).hexdigest(),proof_sha=hashlib.sha256(b).hexdigest(),verified=True))
    checked=dict(rows=result,source_sha=hashlib.sha256(source).hexdigest())
    usage=dict(cpu_seconds=round(elapsed()-t0,4),wall_seconds=round(time.monotonic()-clock,4),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=P/'closed.json'
    if a.record:f.write_text(json.dumps(dict(checked=checked,usage=usage),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==checked
    print(len(result), 'classes, multiplicities', [r['rows'] for r in result],usage)
if __name__=='__main__':main()

