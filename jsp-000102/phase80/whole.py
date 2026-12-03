"""Unconditional model of an entire sorted profile, with prefix lex constraints."""
import sys,json,time,resource,itertools
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase77'))
from decision77 import model,runner,Solver

def order(ed):
    return sorted(ed,key=lambda e:(e[0].bit_count(),*e))

def moves(n,profile):
    for k in range(1,1<<n):yield [x^k for x in range(1<<n)]
    for a,b in itertools.combinations(range(n),2):
        if profile[a]!=profile[b]:continue
        d=(1<<a)|(1<<b)
        yield [x^d if (x&d).bit_count()==1 else x for x in range(1<<n)]
def image(e,p):return tuple(sorted(p[x]for x in e))

def build(n,profile):
    ed,cols,sq=model.cube(n)
    N,cs,_,_=model.compact(n,profile)
    parent=runner.sha(model.dimacs(N,cs))
    lookup={e:i for i,e in enumerate(ed,1)}
    pre=order(ed)[:48]
    for p in moves(n,profile):
        active=[]
        for e in pre:
            a,b=lookup[e],lookup[image(e,p)]
            if a==b:continue
            cs.append(active+[a,-b])
            N+=1
            cs.extend([active+[a,b,N],active+[-a,-b,N]])
            active=[-N]
    return N,cs,ed,cols,sq,parent

def low():
    ed,cols,f=model.cube(3)
    free=set()
    for bits in range(4096):
        if any(all(bits>>(i-1)&1 for i in a)for a in f):continue
        free.add(tuple(sum(bits>>(i-1)&1 for i in col)for col in cols))
    # Test all 125 ordered profiles, including infeasible totals.
    for counts in itertools.product(range(5),repeat=3):
        _,cs,*_=build(3,list(counts))
        with Solver(name='g4',bootstrap_with=cs) as s:
            assert s.solve()==(counts in free)
    return len(free)

def control():
    data=json.loads((D.parents[1]/'verification/q8_odd_square_682.json').read_bytes())
    S={tuple(e)for e in data['edges']}
    profile=[sum(v-u==1<<i for u,v in S) for i in range(8)]
    N,cs,ed,_,_,_=build(8,profile)
    pre=order(ed)[:48];ms=list(moves(8,profile));count=0
    while True:
        orig=tuple(e in S for e in pre)
        for p in ms:
            if tuple(image(e,p)in S for e in pre)>orig:
                S={image(e,p)for e in S};count+=1;break
        else:break
    with Solver(name='g4',bootstrap_with=cs) as s:
        assert s.solve(assumptions=[i if e in S else -i for i,e in enumerate(ed,1)])
    return count
def main():
    a=low();h=control()
    n,cs,e,c,f,parent=build(8,model.PROFILE)
    b=model.dimacs(n,cs)
    base=dict(variables=n,clauses=len(cs),bytes=len(b),sha256=runner.sha(b),
              parent=parent,Q3_free_profiles=a,control_moves=h)
    dest=D/'whole.json'
    if '--emit' in sys.argv:Path(sys.argv[sys.argv.index('--emit')+1]).write_bytes(b)
    if '--record' not in sys.argv:
        assert json.loads(dest.read_bytes())['model']==base
        return print(base)
    runs=[]
    for solver in ['cadical195','g4']:
        now=time.process_time()
        with Solver(name=solver,bootstrap_with=cs,with_proof=True) as s:
            s.conf_budget(140000)
            x=s.solve_limited()
            ans={True:'SAT',False:'UNSAT_UNVERIFIED',None:'UNKNOWN'}[x]
            runs.append(dict(solver=solver,budget=140000,answer=ans,stats=s.accum_stats(),
                             cpu_s=time.process_time()-now))
            if x is True:
                sol=set(s.get_model())
                edges=[pair for i,pair in enumerate(e,1) if i in sol]
                (D/'new.edges').write_text(''.join(f'{u} {v}\n'for u,v in edges))
                assert len(edges)==683 and all(not set(a)<=sol for a in f)
            if x is False:(D/'whole.drat').write_text('\n'.join(s.get_proof())+'\n')
            print(ans,flush=True)
        if x is not None:break
    dest.write_text(json.dumps(dict(model=base,runs=runs,cpu_s=time.process_time(),
        peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=2)+'\n')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    main()
