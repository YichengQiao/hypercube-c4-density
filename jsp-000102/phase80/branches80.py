"""Residual 51+246 A facet cases. Default verifies formulas without solving."""
import sys,json,time,resource
from pathlib import Path
import pysat
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase79'))
import branches79 as parent
from branches79 import model,runner,ge,Solver
BUDGET=24000

def make():
    N,cs,w,e,c,f=parent.make()
    old=json.loads((D.parent/'phase79/branches.json').read_bytes())['base']
    assert old==dict(cnf_sha256=runner.sha(model.dimacs(N,cs)),variables=N,clauses=len(cs))
    low=[v for j in range(2,8)for v in c[j]if e[v-1][0]&3==0]
    high=[v for j in range(2,8)for v in c[j]if e[v-1][0]&3==1]
    def reflect(v):
        a,b=e[v-1]
        return (a^1,b^1)
    assert len(low)==len(high)==192 and {reflect(v)for v in low}=={e[v-1]for v in high}
    counter=model.Counter(N)
    ge(counter,counter.add(low),123)
    ledger=json.loads((D/'facet/ledger.json').read_bytes())['checked']['pending']
    rows=[(r,n,z)for r,n,z in parent.cases(w)if n==1 and (r[1]!=39 or r[2]>=41)]
    assert len(rows)==13 and sorted(r for r,n,z in rows)==sorted(ledger)
    return counter.top,cs+counter.clauses,rows,e,c,f

def run(record):
    if not __debug__:raise RuntimeError("requires assertions")
    t=time.process_time();wall=time.monotonic()
    N,cs,rows,e,c,f=make()
    base=dict(variables=N,clauses=len(cs),cnf_sha256=runner.sha(model.dimacs(N,cs)))
    dest=D/'branches.json'
    report=dict(base=base,solver='cadical195',pysat=pysat.__version__,budget=BUDGET,runs=[])
    if not record:
        old=json.loads(dest.read_bytes())
        assert old['base']==base and old['solver']==report['solver'] and old['budget']==BUDGET
        assert len(old['runs'])==len(rows)
    for idx,(r,n,z) in enumerate(rows):
        formula=cs+[[i]for i in z]
        info=dict(profile=r,multiplicity=n,units=z,cnf_sha256=runner.sha(model.dimacs(N,formula)))
        if not record:
            prev=old['runs'][idx]
            assert all(prev[k]==v for k,v in info.items()) and prev['answer']=='UNKNOWN'
            continue
        start=time.process_time()
        with Solver(name='cadical195',bootstrap_with=formula,with_proof=True)as s:
            s.conf_budget(BUDGET)
            status=s.solve_limited()
            info.update(answer={True:'SAT',False:'UNSAT_UNVERIFIED',None:'UNKNOWN'}[status],
                        stats=s.accum_stats(),cpu=time.process_time()-start)
            if status is True:
                sol=set(s.get_model())
                chosen=[(a,b)for i,(a,b)in enumerate(e,1)if i in sol]
                assert len(set(chosen))==len(chosen)==683
                adj=[set()for _ in range(256)]
                for a,b in chosen:
                    assert 0<=a<b<256 and (a^b).bit_count()==1
                    adj[a].add(b);adj[b].add(a)
                assert all(len(adj[a]&adj[b])<=1 for a in range(256)for b in range(a))
                info['edges']=chosen
            if status is False:info['proof_lines']=s.get_proof()
        report['runs'].append(info)
        report.update(cpu=time.process_time()-t,wall=time.monotonic()-wall,
                      peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        dest.write_text(json.dumps(report,indent=1)+'\n')
        print(r,info['answer'],flush=True)
        if status is True:return
    if not record:print('Matched all 13 formula digests',base['cnf_sha256'])
if __name__=='__main__':run('--record'in sys.argv)
