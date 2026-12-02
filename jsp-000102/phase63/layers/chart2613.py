"""Fix the actual 128 heavy indicators in the complete labelled type-A decision formula."""
from pathlib import Path
from threading import Timer
from hashlib import sha256
import argparse,gzip,json,time,sys
P=Path(__file__).resolve().parent
def model():
    src=P.parents[1]/'phase62/decision/type-a.cnf.gz'
    raw=gzip.decompress(src.read_bytes())
    assert sha256(raw).hexdigest()=='7b1b113e8a402a5d538a5041ed5e1aaa3d941cccecef3132eb33e0551ad6e9e0'
    h,body=raw.split(b'\n',1);assert h==b'p cnf 6382 36477'
    row=json.loads(gzip.decompress((P.parent/'transfer/periods.json.gz').read_bytes()))['charts'][2613]
    holes=int(row[0],16);assert holes.bit_count()==40
    E=[(x,x|1<<d) for x in range(256) for d in range(8) if not x>>d&1]
    units=[(j if not holes>>(x>>1)&1 else -j) for j,(x,y) in enumerate(E,1) if x^y==1]
    assert len(units)==128 and sum(k>0 for k in units)==88
    form=b'p cnf 6382 36605\n'+body+b''.join(f'{s} 0\n'.encode() for s in units)
    return form,dict(variables=6382,clauses=36605,units=128,missing_hex=row[0],sha256=sha256(form).hexdigest()),E
def run(solve):
    form,facts,E=model();dest=P/'chart2613.json'
    if not solve:
        assert facts==json.loads(dest.read_bytes())['formula'];print(facts);return
    try:from pysat.solvers import Glucose4
    except ImportError:
        sys.path.insert(0,str(P.parents[2]/'proof/.deps'));from pysat.solvers import Glucose4
    rows=[list(map(int,l.split()))[:-1] for l in form.splitlines()[1:]]
    start=time.process_time();wall=time.monotonic()
    with Glucose4(bootstrap_with=rows,with_proof=True) as solver:
        solver.conf_budget(350000);alarm=Timer(5.0,solver.interrupt);alarm.start()
        try:r=solver.solve_limited(expect_interrupt=True)
        finally:alarm.cancel();alarm.join()
        status={True:'SAT',False:'UNSAT-unverified',None:'UNKNOWN'}[r]
        if r:
            L=set(solver.get_model());g={e for j,e in enumerate(E,1) if j in L}
            from audit import test
            assert test(g)['full_squares']==0
            (P/'candidate-683.edges').write_text(''.join(f'{x} {y}\n' for x,y in sorted(g)))
        elif r is False:(P/'chart2613.drat.gz').write_bytes(gzip.compress(('\n'.join(solver.get_proof())+'\n').encode(),mtime=0))
        stats=solver.accum_stats()
    out=dict(formula=facts,status=status,conflict_budget=350000,wall_limit=5.0,stats=stats,
             cpu=round(time.process_time()-start,4),wall=round(time.monotonic()-wall,4))
    dest.write_text(json.dumps(out,indent=1)+'\n');print(out)
if __name__=='__main__':run('--solve' in sys.argv)
