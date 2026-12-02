"""One explicit follow-up to the satisfiable raw/corners row; all physical roles remain free."""
from pathlib import Path
import argparse,gzip,hashlib,json,resource,subprocess,sys,tempfile,time

HERE=Path(__file__).resolve().parent
C=HERE.parent/'closure'
sys.path.insert(0,str(C))
from batch import BASE,check_proof,model_check,usage,sha,physical,encode
from check import physical_graph

def formulas(radius):
    T=set(physical.readrow(2061));c,geo=physical.make(2061,None,spins=False,roots_mode='empties',radius=radius)
    # Enumerate covered raw edges from exactly the literals occurring in the old formula.
    used={abs(l)-1 for cl in c.cl for l in cl if 1<=abs(l)<c.one}
    assert used<=set(physical.edges)
    extra=[s for s in physical.faces if used.issuperset(s) and not T.intersection(s)]
    for f in extra:
        for mask in range(16):
            if mask.bit_count()%2==0:c.cl.append([-(e+1) if mask>>j&1 else e+1 for j,e in enumerate(f)])
    raw=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in c.cl)).encode()
    return c,raw,dict(row=2061,roots_radius=radius,original=geo,supplementary_odd_squares=len(extra),
                      cnf_sha256=sha(raw),variables=c.n,clauses=len(c.cl))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--discover',action='store_true')
    p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    out=HERE/'last2061.json'
    earlier=json.loads((HERE/'manifest.json').read_bytes())
    row=next(e for e in earlier['cases'] if e['row']==2061)
    assert row['status']=='SAT' and row['conflicts']==5612
    start=time.monotonic();u=usage();steps=[]
    with tempfile.TemporaryDirectory(prefix='last2061-') as n:
        t=Path(n);exe=t/'drat-trim';src=physical.PROJECT/'proof/q6_recheck/drat-trim.c'
        subprocess.run(['gcc','-O2','-std=gnu99',str(src),'-o',str(exe)],check=True,capture_output=True)
        for r in [0,1]:
            c,raw,m=formulas(r); cert=HERE/f'2061-radius{r}.drat.gz'
            if a.discover:
                from pysat.solvers import Glucose4
                with Glucose4(bootstrap_with=c.cl,with_proof=True) as s:
                    s.conf_budget(20000);res=s.solve_limited()
                    m.update(status={False:'UNSAT',True:'SAT',None:'UNKNOWN'}[res],conflicts=s.accum_stats()['conflicts'])
                    if res is False:
                        proof=('\n'.join(s.get_proof())+'\n').encode()
                        assert proof.splitlines()[-1]==b'0'
                        cert.write_bytes(gzip.compress(proof,compresslevel=6,mtime=0))
                        m.update(proof_sha256=sha(proof),proof_bytes=len(proof))
                    elif res is True:
                        ass=s.get_model();m['local_positive_edges']=[e for e in physical.edges if ass[e]==e+1]
            else:
                facts=json.loads(out.read_bytes())['steps'][r]
                assert all(facts[k]==v for k,v in m.items());m=facts
            if m['status']=='UNSAT':
                proof=gzip.decompress(cert.read_bytes())
                assert sha(proof)==m['proof_sha256'] and len(proof)==m['proof_bytes']
                check_proof(t,raw,proof,exe)
            elif m['status']=='SAT': model_check(c,m['local_positive_edges'])
            oldbits=c.extend_raw(row['local_positive_edges'])
            new_fail=sum(not any(oldbits[abs(l)]==(l>0) for l in cl) for cl in c.cl)
            if a.discover:m['old_extension_falsified_clauses']=new_fail
            else:assert new_fail==m['old_extension_falsified_clauses']
            steps.append(m);print(r,m['status'],m['conflicts'],m['supplementary_odd_squares'],new_fail,flush=True)
            if m['status']=='UNSAT':break
    if a.discover:out.write_bytes(encode(dict(steps=steps,conflict_limit_each=20000)))
    result=dict(final=steps[-1]['status'],case_sha256=sha(out.read_bytes()),cpu_seconds=round(usage()-u,4),
                wall_seconds=round(time.monotonic()-start,4),
                max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
    if a.receipt:a.receipt.write_bytes(encode(result))
    print(result)
if __name__=='__main__':main()
