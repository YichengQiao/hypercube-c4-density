"""Repair lengths at D=57. Inherits the whole-profile symmetry from phase 80."""
from pathlib import Path
import sys,json,itertools,resource,time
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase84'))
import decision84 as old
from decision84 import model,runner,Solver,ge
def count(n,profile,t=None):
    N,cs,W,e,f=old.count(n,profile)
    c=model.Counter(N+len(e))
    V=c.add(list(range(N+1,N+1+len(e))))
    axis=[[]for _ in range(n)];star=[[]for _ in range(2**n)]
    around=[[]for _ in range(len(e)+1)]
    for j,(x,y)in enumerate(e,1):
        star[x].append(j+N);star[y].append(j+N)
    for sq in f:
        h=c.gate(tuple(sq),False)
        p=c.gate(tuple(N+j for j in sq),False)
        c.clauses.extend([[p,h],[-p,-h]])
        a=set()
        for j in sq:
            x,y=e[j-1];a.add((x^y).bit_length()-1)
            around[j].append(p)
        assert len(a)==2
        for i in a:axis[i].append(p)
    if n==8:
        assert t in (15,17)
        for a in axis:ge(c,c.add(a),5)
        for a in star:
            c.clauses.extend([[-j for j in row]for row in itertools.combinations(a,5)])
        if t==15:
            charged=[]
            for j,p in enumerate(around[1:],1):
                assert len(p)==7
                c.clauses.append([-(j+N)]+[-x for x in p])
                z=c.add(p)[2]
                c.top+=1;r=c.top
                c.clauses.extend([[-r,j+N],[-r,z]])
                charged.append(r)
            ge(c,c.add(charged),5)
        cs.extend(model.pins([W,V],[57,t]))
    return c.top,cs+c.clauses,W,V,e,f

def check():
    _,cols,f=model.cube(3)
    occ=lambda m,q:sum((m>>(i-1))&1 for i in q)
    sig=lambda m:sum((occ(m,q)%2)<<i for i,q in enumerate(f))
    parity={}
    for m in range(4096):parity.setdefault(sig(m),set()).add(m.bit_count())
    ok=set()
    for m in range(4096):
        if any(occ(m,q)==4 for q in f):continue
        p=tuple(occ(m,q)for q in cols);b=63^sig(m)
        ok.update((p,b.bit_count(),i) for i in parity[b])
    for p in itertools.product(range(5),repeat=3):
        _,cs,W,V,_,_=count(3,p)
        with Solver(name='g4',bootstrap_with=cs)as s:
            for d,t in itertools.product(range(7),range(13)):
                assert s.solve(assumptions=[k for k, in model.pins([W,V],[d,t])])==((p,d,t)in ok)
    return len(ok)
def main():
    ctl=check()
    record='--record'in sys.argv
    rows=[]
    for t in [15,17]:
        name='57-'+str(t)
        N,a,_,_,e,f=count(8,model.PROFILE,t)
        b=model.dimacs(N,a)
        entry=dict(name=name,variables=N,clauses=len(a),bytes=len(b),sha256=runner.sha(b))
        if '--emit'in sys.argv:(Path(sys.argv[sys.argv.index('--emit')+1])/(name+'.cnf')).write_bytes(b)
        row=dict(model=entry)
        if record:
            start=time.process_time()
            with Solver(name='cadical195',bootstrap_with=a,with_proof=True)as s:
                s.conf_budget(120000)
                z=s.solve_limited()
                row.update(result={True:'SAT',None:'UNKNOWN',False:'UNSAT_UNVERIFIED'}[z],
                           cpu_s=time.process_time()-start,stats=s.accum_stats())
                if z is True:
                    S=set(s.get_model())
                    A=[xy for i,xy in enumerate(e,1)if i in S]
                    (D/'683.edges').write_text(''.join('%d %d\n'%t for t in A))
                    assert len(A)==683 and all(not set(q)<=S for q in f)
                if z is False:(D/(name+'.drat')).write_text('\n'.join(s.get_proof())+'\n')
            print(name,row['result'],flush=True)
        rows.append(row)
        if row.get('result')=='SAT':break
    dest=D/'decision.json'
    if record:dest.write_text(json.dumps(dict(Q3=ctl,runs=rows,cpu_s=time.process_time(),
                        peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
    else:
        r=json.loads(dest.read_bytes())
        assert r['Q3']==ctl and [v['model']for v in rows]==[v['model']for v in r['runs']]
        print(ctl,'feasible cube-of-dimension-3 triples, all CNF hashes checked')
if __name__=='__main__':
    if not __debug__:raise ValueError
    main()
