"""Independent SAT encoding of each local edit radius. Only UNSAT runs with proof count as closed."""
from pathlib import Path
from itertools import combinations
from pysat.card import ITotalizer
from pysat.solvers import Glucose4
import json,sys,time
P=Path(__file__).resolve().parent
def query(s,t,cap):
    g={tuple(map(int,l.split())) for l in (P.parents[1]/'phase56/formal/A-one-square.edges').read_text().splitlines()}
    old={(v-128*s,w-128*s) for v,w in g if v>>7==w>>7==s}
    E=[(v,w) for v,w in combinations(range(128),2) if (v^w).bit_count()==1]
    V={e:i+1 for i,e in enumerate(E)}
    cnf=[];last=len(V)
    for x,y in combinations(range(128),2):
        d=x^y
        if d.bit_count()!=2 or x&d:continue
        z=x^(d&-d);w=x^(d^(d&-d));f=[(x,z),(x,w),(z,y),(w,y)]
        cnf.append([V[e] if e in old else -V[e] for e in f])
    for G,eq in [(old,False),(set(E)-old,True)]:
        lits=sorted(V[e] for e in G)
        with ITotalizer(lits=lits,ubound=t,top_id=last) as c:
            cnf+=c.cnf.clauses;cnf.append([-c.rhs[t]]);last=c.top_id
        if eq and t:
            # ITotalizer supports the upper implication only. Force >=t via a separate, 
            # bidirectional dynamic program for "at least j true inputs in prefix i".
            prev=[]
            for lit in lits:
                row=[]
                for j in range(min(len(prev)+1,t)):
                    last+=1;q=last;row.append(q)
                    # q -> prev[j] or (lit and prev[j-1]); a missing top prev counts false
                    carry=([prev[j]] if j<len(prev) else [])
                    cnf.append([-q,*carry,lit])
                    if j:cnf.append([-q,*carry,prev[j-1]])
                prev=row
            cnf.append([prev[t-1]])
    for aa,dd in json.loads((P/f'facet-{s}.json').read_bytes()):
        if len(aa)!=t:continue
        ids=aa+dd;cnf.append([-V[(e//8,e//8^1<<(e%8))] for e in ids])
    start=time.process_time()
    with Glucose4(bootstrap_with=cnf,with_proof=True) as solver:
        solver.conf_budget(cap);ans=solver.solve_limited(expect_interrupt=True)
        status='UNSAT' if ans is False else 'UNKNOWN' if ans is None else 'SAT'
        return status,solver.accum_stats()['conflicts'],round(time.process_time()-start,3)
if __name__=='__main__':
    for s in range(2):
        print(s,[query(s,t,2500) for t in range(1,9)],flush=True)
