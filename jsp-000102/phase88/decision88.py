"""Refine profile A at D=57, with a nearest repair of length fifteen."""
from pathlib import Path
import sys,itertools,json,resource,time
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase85'))
import decision85 as prev
import whole88
prev.old=whole88
from decision85 import model,runner,Solver,ge
def both(c,bits):
    c.top+=1;x=c.top
    c.clauses.extend([[-x,t]for t in bits]+[[x]+[-t for t in bits]])
    return x
def counters(c,off,e,f):
    additions={j:both(c,[off+j,j])for j in range(1,len(e)+1)}
    drops=[both(c,[off+j,-j])for j in additions]
    heavy=c.add([off+j for j,(x,y)in enumerate(e,1)if x^y==1])[0]
    r=c.add(drops)
    pay=[]
    for q in f:
        a=[additions[j]for j in q]
        pay.extend([c.gate(a,True),both(c,a)])
    C=c.add(pay)
    if len(e)==1024:
        # Source signs are exactly the XOR of the target and the switch.
        src={j:c.gate((off+j,j),False) for j in additions}
        frames={i:[]for i in additions}
        dirs={j:x^y for j,(x,y)in enumerate(e,1)}
        for q in f:
            for j in q:
                a,=[i for i in q if j!=i and dirs[j]==dirs[i]]
                arms=[src[i]for i in q if dirs[j]!=dirs[i]]
                frames[j].append(both(c,[additions[a],*arms]))
        guard=[-j if 7>>k&1 else j for k,j in enumerate(r)]
        for j,w in frames.items():
            assert len(w)==7
            c.clauses.extend([*guard,-drops[j-1],*(-v for v in row)]for row in itertools.combinations(w,4))
    return r,heavy,C
def check():
    e,_,f=model.cube(2)
    assert len(e)==4 and len(f)==1
    c=model.Counter(8);r,h,a=counters(c,4,e,f)
    with Solver(name='g4',bootstrap_with=c.clauses)as s:
        for g,w in itertools.product(range(16),repeat=2):
            given=[j if (g+16*w)>>(j-1)&1 else -j for j in range(1,9)]
            v=sum((w>>i)&1 for i,(x,y)in enumerate(e)if x^y==1)%2
            pins=[k for k, in model.pins([r,[h],a],[(w&~g).bit_count(),v,(w&g).bit_count()//2])]
            assert s.solve(assumptions=given+pins)
            for k in pins:assert not s.solve(assumptions=given+[-k])
    return prev.check()
def main():
    ctl=check()
    record='--record'in sys.argv
    rows=[]
    offset=prev.old.count(8,model.PROFILE)[0]
    N,base,_,_,e,f=prev.count(8,model.PROFILE,15)
    c=model.Counter(N); r,h,C=counters(c,offset,e,f)
    N=c.top;base.extend(c.clauses)
    for k,b in itertools.product((7,6,5),(0,1)):
        name=f'57-15-{k}-{b}'
        g=model.Counter(N)
        ge(g,[-j for j in C],2**len(C)-1-(23-3*k))
        a=base+model.pins([r,[h]],[k,b])+g.clauses
        b=model.dimacs(N,a)
        entry=dict(name=name,variables=N,clauses=len(a),bytes=len(b),sha256=runner.sha(b))
        if '--emit'in sys.argv:(Path(sys.argv[sys.argv.index('--emit')+1])/(name+'.cnf')).write_bytes(b)
        row=dict(model=entry)
        if record:
            start=time.process_time()
            with Solver(name='cadical195',bootstrap_with=a,with_proof=True)as s:
                s.conf_budget(50000)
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
