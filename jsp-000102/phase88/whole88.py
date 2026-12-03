"""Profile A conditional on q1, q3, q4, q5, q6, the distance results and earlier facet bounds."""
import sys,itertools,json,resource,time
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase80'))
from whole import model,build,runner,Solver,low,control
from decision77 import ge
def count(n,profile):
    N,cs,e,cols,f,p=build(n,profile)
    c=model.Counter(N)
    odd=[c.gate(tuple(row),False)for row in f]
    # c.add supports signed input bits. Negative parity means an even square.
    W=c.add([-v for v in odd])
    for i,col in enumerate(cols):
        used=set(col)
        cross=c.add([-b for b,row in zip(odd,f,strict=True) if used.intersection(row)])
        d=57 if n==8 else 6
        guard=[-v if d>>j&1 else v for j,v in enumerate(W)]
        start=len(c.clauses)
        ge(c,cross,9 if n==8 else 4)
        for j in range(start,len(c.clauses)):c.clauses[j]=guard+c.clauses[j]
        # Bound both facet sizes through one counter. Together they exhaust
        # all edge variables in directions other than i.
        low={k for k,(x,y) in enumerate(e,1) if not ((x|y)>>i&1)}
        size=c.add(sorted(low))
        cap=304 if n==8 else 3
        ge(c,size,sum(profile)-profile[i]-cap)
        ge(c,[-j for j in size],(1<<len(size))-1-cap)
        if not i or n<8:continue
        assert profile[0]==88 and all(u==85 for u in profile[1:])
        quota={j:c.add(sorted(low.intersection(E)))for j,E in enumerate(cols)if i!=j}
        heavy=quota.pop(0)
        ge(c,heavy,37);ge(c,[-j for j in heavy],(1<<len(heavy))-1-51)
        def neq(w,m):
            assert 0<=m<(1<<len(w))
            return [-v if m>>k&1 else v for k,v in enumerate(w)]
        dist=sorted({p for row in [(38,40,41,41,43,43),(38,40,40,41,43,44),(38,40,40,42,43,43),(38,40,41,41,42,44),(38,40,41,42,42,43)]for p in itertools.permutations(row)})
        assert len(dist)==1440
        for half in (0,1):
            guard=neq(heavy,37 if half else 51)
            for values in dist:
                ban=guard.copy()
                for j,w in zip(sorted(quota),values,strict=True):
                    ban+=neq(quota[j],85-w if half else w)
                c.clauses.append(ban)
            board=guard+neq(size,301 if half else 297)
            for j,x in quota.items():
                t=len(c.clauses)
                if half:ge(c,[-k for k in x],(1<<len(x))-1-47)
                else:ge(c,x,38)
                for row in range(t,len(c.clauses)):c.clauses[row]=guard+list(c.clauses[row])
                # If this side has an ordinary column 38 and total 297,
                # no other ordinary count is below 40, and three 40s are impossible.
                cond=board+neq(x,47 if half else 38)
                remaining=[q for a,q in quota.items()if a!=j]
                for q in remaining:
                    for r in (38,39):c.clauses.append(cond+neq(q,85-r if half else r))
                for seq in itertools.combinations(remaining,3):
                    c.clauses.append(cond+sum((neq(q,45 if half else 40)for q in seq),[]))
    return c.top,cs+c.clauses,W,e,f
def check():
    e,cols,f=model.cube(3)
    ok=set()
    for mask in range(1<<12):
        k=lambda l:sum(mask>>(j-1)&1 for j in l)
        if any(k(u)==4 for u in f):continue
        ok.add((tuple(k(col)for col in cols),sum(k(u)%2==0 for u in f)))
    for p in itertools.product(range(5),repeat=3):
        N,cs,W,_,_=count(3,p)
        with Solver(name='g4',bootstrap_with=cs) as s:
            for d in range(7):
                assert s.solve(assumptions=[v for v, in model.pins([W],[d])])==((p,d)in ok)
    return len(ok)
def main():
    ctl=check()
    N,cs,W,e,f=count(8,model.PROFILE)
    record='--record'in sys.argv
    rows=[]
    for name,l,u in [('all57',57,None),('57',57,57),('rest',59,None)]:
        c=model.Counter(N)
        ge(c,W,l)
        if u is not None:ge(c,[-v for v in W],(1<<len(W))-1-u)
        a=cs+c.clauses;b=model.dimacs(N,a)
        entry=dict(name=name,variables=N,clauses=len(a),bytes=len(b),sha256=runner.sha(b))
        if '--emit'in sys.argv:(Path(sys.argv[sys.argv.index('--emit')+1])/(name+'.cnf')).write_bytes(b)
        row=dict(model=entry)
        if record:
            start=time.process_time()
            with Solver(name='cadical195',bootstrap_with=a,with_proof=True)as s:
                s.conf_budget(100000)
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
    dest=D/'whole.json'
    if record:dest.write_text(json.dumps(dict(Q3=ctl,runs=rows,cpu_s=time.process_time(),
                        peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
    else:
        r=json.loads(dest.read_bytes())
        assert r['Q3']==ctl and [v['model']for v in rows]==[v['model']for v in r['runs']]
        print(ctl,'feasible cube-of-dimension-3 pairs, all CNF hashes checked')
if __name__=='__main__':
    if not __debug__:raise ValueError
    main()
