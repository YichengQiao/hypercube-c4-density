"""Complete profile-A disjunction with the phase-71 adjacent-cut and column bounds.

For any ordinary column in a cut normal to a different ordinary column,
the vertical 51 theorem forces at most 50 edges: otherwise delete to 51
in that column. The other six columns then have at most 248 edges, and
at most 264 on the opposite side by two Q6 bounds. Together with 85
these give 597, below the required 598. In the case with a twelve-hole
side, the other six cuts have no 12 or 13 by the adjacent-cut results;
their two hole counts sum to 40 and each lies between 14 and 26.
After the phase70 normalization all added constraints are thus necessary.
The parent has the exact physical counts and forbids all 1,792 squares.

Default rebuilds digests/controls. --emit PATH writes both DIMACS files
to a new directory. --record reruns the bounded experiments.
"""
from pathlib import Path
import argparse,gzip,hashlib,importlib.util,json,resource,subprocess,tempfile,time
D=Path(__file__).resolve().parent
parent=D.parent/'phase70'
spec=importlib.util.spec_from_file_location('old70',parent/'decision.py')
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
def sha(b):return hashlib.sha256(b).hexdigest()
def cases():
    ref=json.loads((parent/'decision.json').read_bytes())
    for row,cs,edges,cols,fs in old.cases():
        m=row['twelve_axes'];assert ref[m]['formula']==row
        n=row['n'];count=0
        assert len(set(edges))==1024 and len(set(map(frozenset,fs)))==1792
        for i,v in enumerate(cols):
            for j in range(1,8):
                if j==i or (i==0 and (not m or j==1)):continue
                for s in (0,1):
                    bits=[k for k in v if (edges[k-1][0]>>j)&1==s]
                    check=[t for t,(a,b)in enumerate(edges,1) if a^b==1<<i and ((a>>j)&1)==s==((b>>j)&1)]
                    assert check==bits and len(bits)==64
                    with old.ITotalizer(lits=bits,ubound=50,top_id=n)as th:
                        n=th.top_id;cs.extend(th.cnf.clauses);cs.append([-th.rhs[50]])
                    count+=1
        assert count==84+m*12
        raw=old.model.dimacs(n,cs)
        info=dict(twelve_axes=m,variables=n,clauses=len(cs),bytes=len(raw),sha256=sha(raw),
                  parent_sha256=row['sha'],half_bounds=count)
        yield info,raw,cs,edges,cols,fs
def controls():
    # For every attainable split of each total the two <=50 pins are exact.
    for total,low in ((85,35),(88,38)):
        for a in range(total-64,65):
            assert (a<=50 and total-a<=50)==(low<=a<=50)
    with old.ITotalizer(lits=list(range(1,65)),ubound=50,top_id=64)as th:
        with old.Solver(name='glucose4',bootstrap_with=th.cnf.clauses+[[-th.rhs[50]]])as s:
            for k in range(65):
                fixed=[i if (17*i)%64<k else -i for i in range(1,65)]
                assert s.solve(assumptions=fixed)==(k<=50)
def test_graph(v,edges,cols,fs):
    v=set(v);keep=[e for i,e in enumerate(edges,1)if i in v]
    assert len(keep)==683 and not any(set(f)<=v for f in fs)
    assert [sum(i in v for i in c)for c in cols]==[88]+[85]*7
    nb=[set() for _ in range(256)]
    for a,b in keep:
        assert (a^b).bit_count()==1 and b not in nb[a]
        nb[a].add(b);nb[b].add(a)
    assert all(len(nb[a]&nb[b])<=1 for a in range(256)for b in range(a))
    (D/'witness683.json').write_text(json.dumps(keep))
def drat(raw,blob):
    with tempfile.TemporaryDirectory()as tmp:
        wd=Path(tmp)
        subprocess.run(['gcc','-O2',D.parents[1]/'proof/q6_recheck/drat-trim.c','-o',wd/'checker'],check=True)
        (wd/'f').write_bytes(raw);(wd/'p').write_bytes(blob)
        r=subprocess.run([wd/'checker','f','p','-C'],cwd=wd,capture_output=True,check=True)
        assert b's VERIFIED'in r.stdout
def run(args):
    start=time.process_time();wall=time.monotonic()
    path=D/'decision.json';out=[]
    prior=None if args.record else json.loads(path.read_bytes());controls()
    if args.emit:args.emit.mkdir(parents=True)
    for info,raw,cs,edges,cols,fs in cases():
        m=info['twelve_axes'];print(info,flush=True)
        if args.emit:(args.emit/f'A{m}.cnf').write_bytes(raw)
        proofpath=D/f'A{m}.drat.gz'
        if not args.record:
            stored=prior['cases'][m]
            assert stored['formula']==info
            if any(x['answer']=='UNSAT' for x in stored['runs']):drat(raw,gzip.decompress(proofpath.read_bytes()))
            continue
        jobs=[]
        for name in ('cadical195','glucose4'):
            t=time.process_time();ans=None
            if t-start>=80:break
            request=80000 if t-start<62 else 12000
            with old.Solver(name=name,bootstrap_with=cs,with_proof=True)as s:
                s.conf_budget(request);ans=s.solve_limited()
                state={None:'UNKNOWN',True:'SAT',False:'UNSAT'}[ans]
                jobs.append(dict(solver=name,requested_conflicts=request,answer=state,
                                 cpu_s=round(time.process_time()-t,3),stats=s.accum_stats()))
                print(jobs[-1],flush=True)
                if ans is True:test_graph(s.get_model(),edges,cols,fs);break
                if ans is False:
                    blob=('\n'.join(s.get_proof())+'\n').encode()
                    drat(raw,blob);proofpath.write_bytes(gzip.compress(blob,mtime=0));break
        out.append(dict(formula=info,runs=jobs))
        record=dict(cases=out,threshold_tests=65,cpu_s=round(time.process_time()-start,3),
                    wall_s=round(time.monotonic()-wall,3),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        path.write_text(json.dumps(record,indent=1)+'\n')
        if jobs and jobs[-1]['answer']=='SAT':break
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--emit',type=Path)
    run(ap.parse_args())

