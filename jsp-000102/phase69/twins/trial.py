"""Two twelve-hole sides. No physical edge is preassigned in either decision instance."""
import argparse,gzip,hashlib,itertools,json,resource,subprocess,sys,tempfile,time
from pathlib import Path
from pysat.card import ITotalizer
from pysat.solvers import Solver
import pysat
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'quadrants'))
from full_a import build,model

CASES=[[4,8,8,20],[5,7,7,21]]
def sha(b):return hashlib.sha256(b).hexdigest()
def parent():
    info,clauses,edges,cols,squares=build(True)
    assert info==json.loads((D.parent/'quadrants/sharp_a.json').read_bytes())['encoding']
    raw=gzip.decompress((model.HERE/'type-a.cnf.gz').read_bytes())
    _,_,top,at=raw.splitlines()[0].split();n=int(top);pos=int(at)
    # Physical reconstruction by explicit free bits instead of filtering on selected coordinates.
    lookup={p:i for i,p in enumerate(edges,1)};groups=[];rhs=[]
    for a,b in itertools.product(range(2),repeat=2):
        lo=[8*j+2*a+4*b for j in range(32)]
        v=[lookup[x,x+1] for x in lo]
        assert len(v)==32 and len(set(v))==32
        with ITotalizer(lits=v,ubound=31,top_id=n) as t:
            assert clauses[pos:pos+len(t.cnf.clauses)]==t.cnf.clauses
            n=t.top_id;pos+=len(t.cnf.clauses);rhs.append(list(t.rhs))
            # Isolated, independently checked threshold clips. No upstream formulas enter these controls.
            for k in [case[len(groups)] for case in CASES]:
                with Solver(name='cadical195',bootstrap_with=t.cnf.clauses+[[-t.rhs[32-k]]]) as solver:
                    for count in range(33):
                        signs=[z if i<count else -z for i,z in enumerate(v)]
                        assert solver.solve(assumptions=signs)==(count<=32-k)
        groups.append(v)
    assert sorted(sum(groups,[]))==sorted(cols[0])
    return info,clauses,edges,cols,squares,groups,rhs

def audit(keep,holes,edges,cols,squares,groups):
    assert [sum(x not in keep for x in group) for group in groups]==holes
    assert all(not all(v in keep for v in f) for f in squares)
    assert [sum(x in keep for x in group) for group in cols]==[88]+[85]*7
    G=[p for i,p in enumerate(edges,1) if i in keep]
    assert len(G)==len(set(G))==683 and all((x^y).bit_count()==1 for x,y in G)
    adj=[set() for _ in range(256)]
    for x,y in G:adj[x].add(y);adj[y].add(x)
    assert all(len(a&b)<2 for a,b in itertools.combinations(adj,2))
    (D/'683.edges').write_text(''.join(f'{x} {y}\n' for x,y in G))

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--solve',action='store_true')
    ap.add_argument('--dimacs',type=int,choices=(4,5));opt=ap.parse_args()
    start=time.process_time();wall=time.monotonic()
    assert pysat.__version__=='1.9.dev25'
    base,cs,edges,cols,squares,groups,rhs=parent()
    reports=[];measures=[];solves=[]
    for holes in CASES:
        assert holes[0]+holes[1]==holes[0]+holes[2]==12 and sum(holes)==40
        units=[-s[32-k] for k,s in zip(holes,rhs,strict=True)]
        instance=cs+[[u] for u in units]
        raw=model.dimacs(base['variables'],instance)
        if opt.dimacs==holes[0]:sys.stdout.buffer.write(raw);return
        reports.append(dict(holes=holes,units=units,variables=base['variables'],clauses=len(instance),bytes=len(raw),sha256=sha(raw)))
        if not (opt.record or opt.solve):continue
        for name in ('cadical195','glucose4'):
            t=time.process_time()
            with Solver(name=name,bootstrap_with=instance,with_proof=True) as s:
                request=45000;s.conf_budget(request);ans=s.solve_limited()
                row=dict(k=holes[0],solver=name,requested_conflicts=request,stats=s.accum_stats(),
                         answer='UNKNOWN' if ans is None else 'SAT' if ans else 'UNSAT')
                if ans is True:audit(set(s.get_model()),holes,edges,cols,squares,groups)
                if ans is False:
                    proof=('\n'.join(s.get_proof())+'\n').encode();row['proof_sha256']=sha(proof)
                    with tempfile.TemporaryDirectory() as folder:
                        p=Path(folder);(p/'f').write_bytes(raw);(p/'d').write_bytes(proof)
                        subprocess.run(['gcc','-O2',D.parents[2]/'proof/q6_recheck/drat-trim.c','-o',p/'c'],check=True)
                        result=subprocess.check_output([p/'c',p/'f',p/'d'])
                        assert b's VERIFIED' in result
                    (D/f'{name}-{holes[0]}.drat.gz').write_bytes(gzip.compress(proof,mtime=0))
                solves.append(row);measures.append(round(time.process_time()-t,4));print(row,flush=True)
    ck=dict(base=base,physical_groups=groups,threshold_tests=264,cases=reports,pysat=pysat.__version__)
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    use=dict(cpu_seconds=round(time.process_time()-start+r.ru_utime+r.ru_stime,4),wall_seconds=round(time.monotonic()-wall,4),
             peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,solver_seconds=measures)
    f=D/'trial.json'
    if opt.record:f.write_text(json.dumps(dict(encoding=ck,solves=solves,usage=use),indent=1)+'\n')
    else:
        original=json.loads(f.read_bytes());assert original['encoding']==ck
        if opt.solve:assert original['solves']==solves
    print(reports,use)
if __name__=='__main__':main()

