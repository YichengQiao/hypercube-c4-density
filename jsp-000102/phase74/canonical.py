"""A physical SAT model. All direction quotas are preserved by Block74.canonical."""
from pathlib import Path
import sys,hashlib,argparse,json,resource,subprocess,tempfile,gzip,itertools,time
D=Path(__file__).resolve().parent
J=D.parent
sys.path.insert(0,str(J/'phase56/decision-a'))
import model
from pysat.solvers import Solver

def add(n,edges,faces,top,clauses,pattern):
    triples={i:[]for i,(x,y)in enumerate(edges,1)if x.bit_count()%2==pattern[(x^y).bit_length()-1]}
    for f in faces:
        for e in f:
            if e in triples:triples[e].append([y for y in f if y!=e])
    for e,row in triples.items():
        assert len(row)==n-1
        gates=[]
        for t in row:
            top+=1;gates.append(top)
            clauses.extend([[-top,u]for u in t])
        for g in gates:
            clauses.append([e]+[v for v in gates if v!=g])
    return top
def control():
    n=3;e,c,s=model.cube(n);count=0;counts=[]
    for pat in itertools.product(range(2),repeat=n):
        cs=[[-v for v in f]for f in s]
        add(n,e,s,len(e),cs,pat)
        orig=set();now=set();accepted=0
        with Solver(name='glucose4',bootstrap_with=cs)as sol:
            for k in range(4096):
                u={v+1 for v in range(12)if k>>v&1}
                free=all(not set(f)<=u for f in s)
                q=tuple(len(set(h)&u)for h in c)
                if free and min(q)>=3:orig.add(q)
                raw=free and all(
                    sum(v in f and set(f)-u=={v} for f in s)>=2
                    for d,r in enumerate(c)for v in r if v not in u and e[v-1][0].bit_count()%2==pat[d])
                status=sol.solve(assumptions=[v if v in u else -v for v in range(1,13)])
                assert status==raw
                if status and min(q)>=3:now.add(q)
                accepted+=status
        assert orig==now and orig
        counts.append(accepted)
    # Existential equivalence for every sorted strictly dense four-cube profile.
    e,c,s=model.cube(4)
    for q in itertools.combinations_with_replacement(range(5,9),4):
        top,cs,*_=model.compact(4,q)
        with Solver(name='glucose4',bootstrap_with=cs)as sol:base=sol.solve()
        for pat in [[0]*4,[1,0,1,0]]:
            extra=[]
            add(4,e,s,top,extra,pat)
            with Solver(name='glucose4',bootstrap_with=cs+extra)as sol:assert sol.solve()==base
        count+=1
    return dict(Q3=counts,Q4_profiles=count)
def build(mode):
    e,c,s=model.cube(8)
    if mode=='A':
        top,cs,*_=model.compact(8,model.PROFILE)
    else:
        ctr=model.Counter(len(e));v=ctr.add(range(1,1025));top=ctr.top
        cs=[[-u for u in f]for f in s]+ctr.clauses+model.pins([v],[683])
    top=add(8,e,s,top,cs,[0]*8)
    raw=model.dimacs(top,cs)
    return e,c,s,cs,raw,dict(variables=top,clauses=len(cs),bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
def verify_unsat(raw,proof):
    with tempfile.TemporaryDirectory()as tmp:
        wd=Path(tmp);(wd/'f').write_bytes(raw);(wd/'p').write_bytes(proof)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',wd/'checker'],check=True)
        r=subprocess.run([wd/'checker','f','p','-C'],cwd=wd,capture_output=True,check=True)
        assert b's VERIFIED'in r.stdout
def go(o):
    t=time.process_time();ck=control();logs=[]
    if o.emit:o.emit.mkdir(exist_ok=False)
    for mode in ['A','any']:
        e,c,s,cs,raw,v=build(mode)
        ck[mode]=v
        if o.emit:(o.emit/(mode+'.cnf')).write_bytes(raw)
        proof=D/(mode+'.drat.gz')
        if not o.record and proof.exists():verify_unsat(raw,gzip.decompress(proof.read_bytes()))
        if not o.record:continue
        for which in ['cadical195','glucose4']:
            with Solver(name=which,bootstrap_with=cs,with_proof=True)as a:
                b=time.process_time();a.conf_budget(80000);st=a.solve_limited()
                logs.append(dict(mode=mode,name=which,stats=a.accum_stats(),cpu_s=time.process_time()-b,
                    status={True:'SAT',False:'UNSAT',None:'UNKNOWN'}[st],budget=80000))
                if st is True:
                    seen=set(a.get_model());pairs=[q for i,q in enumerate(e,1)if i in seen]
                    (D/'witness.json').write_text(json.dumps(pairs))
                    assert len(pairs)==683 and all(not set(f)<=seen for f in s)
                    if mode=='A':assert tuple(len(set(x)&seen)for x in c)==model.PROFILE
                    print('WITNESS',flush=True);return
                if st is False:
                    blob=('\n'.join(a.get_proof())+'\n').encode()
                    verify_unsat(raw,blob);proof.write_bytes(gzip.compress(blob,mtime=0));break
    path=D/'canonical.json'
    if o.record:path.write_text(json.dumps(dict(checked=ck,logs=logs,cpu_s=time.process_time()-t,
                peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
    assert ck==json.loads(path.read_bytes())['checked']
    print(ck,logs)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--emit',type=Path);p.add_argument('--record',action='store_true')
    go(p.parse_args())
