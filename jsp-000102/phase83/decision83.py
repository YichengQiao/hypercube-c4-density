"""Conditional physical A model at exactly 55 even squares."""
import sys,itertools,json,resource,time
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase80'))
from whole import model,build,runner,Solver,low,control
from decision77 import ge
def count(n,profile,T,v,z):
    N,cs,e,cols,f,p=build(n,profile)
    c=model.Counter(N)
    odd=[c.gate(tuple(row),False)for row in f]
    # c.add supports signed input bits. Negative parity means an even square.
    W=c.add([-v for v in odd])
    edits=list(range(c.top+1,c.top+len(e)+1))
    c.top+=len(e)
    for row,h in zip(f,odd):
        y=c.gate(tuple(edits[j-1]for j in row),False)
        c.clauses.extend([[y,h],[-y,-h]])
    total=c.add(edits)
    c.clauses.extend(model.pins([total],[T]))
    for i,l in enumerate(edits,1):
        c.clauses.append([-l]+[h for h,row in zip(odd,f) if i in row])
    pivots=[]
    for K in map(set,cols):
        axis=c.add([-h for h,b in zip(odd,f)if K.intersection(b)])
        E=c.add([edits[i-1]for i in sorted(K)])
        ge(c,axis,v)
        c.top+=1;p=c.top;pivots.append(p)
        c.clauses.extend([[-p,*b] for b in model.pins([axis],[v])])
        i=len(c.clauses)
        ge(c,[-l for l in E],(1<<len(E))-1-z)
        for j in range(i,len(c.clauses)):c.clauses[j]=[-p,*c.clauses[j]]
    c.clauses.append(pivots)
    return c.top,cs+c.clauses,W,e,f
def check():
    e,cols,f=model.cube(3)
    ok=set()
    bits=set()
    for w in map(set,itertools.combinations(range(1,13),3)):
        q=tuple(len(w.intersection(b))%2 for b in f)
        if any(not any(i in row and not h for row,h in zip(f,q))for i in w):continue
        b=[sum(u for r,u in zip(f,q) if set(t).intersection(r)) for t in cols]
        if min(b)==1 and any(x==1 and len(w.intersection(t))<=1 for x,t in zip(b,cols)):bits.add(q)
    for mask in range(1<<12):
        k=lambda l:sum(mask>>(j-1)&1 for j in l)
        if any(k(u)==4 for u in f):continue
        if tuple(int(k(u)%2==0)for u in f)not in bits:continue
        if any(not any(k(b)%2==0 and set(col).intersection(b)for b in f)for col in cols):continue
        ok.add((tuple(k(col)for col in cols),sum(k(u)%2==0 for u in f)))
    for p in itertools.product(range(5),repeat=3):
        N,cs,W,_,_=count(3,p,3,1,1)
        with Solver(name='g4',bootstrap_with=cs) as s:
            for d in range(7):
                assert s.solve(assumptions=[v for v, in model.pins([W],[d])])==((p,d)in ok)
    return len(ok)
def main():
    ctl=check()
    record='--record'in sys.argv
    rows=[]
    for v in (7,9):
        name,l,u=f'A55-min{v}',55,55
        N,cs,W,e,f=count(8,model.PROFILE,15,v,(v-1)//2)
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
        print(ctl,'feasible cube-of-dimension-3 pairs, all CNF hashes checked')
if __name__=='__main__':
    if not __debug__:raise ValueError
    main()
