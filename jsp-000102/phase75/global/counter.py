"""Physical control passing both the singleton and the majority conditions in every direction."""
from forest import *
def valid(pairs):
    g={check.edge(x,(x^y).bit_length()-1)for x,y in pairs}
    assert len(g)==len(pairs) and all(0<=x<y<256 and (x^y).bit_count()==1 for x,y in pairs)
    a=check.inspect(g)
    assert min(check.counts(g))>=65 and all(
      sum(1-2*check.signs(k)for k in g if k%8==d)>=0 for d in range(8))
    assert all(len(v)>=2 for k,v in a.items()if not check.signs(k))
    u={check.edge(x,7)for x in [0,3,6]}
    v=set().union(*(a[k]for k in u))
    assert v=={check.edge(x,7)for x in [1,4,7]}
    fixed=(g|u)-v;check.inspect(fixed)
    assert check.counts(g)==check.counts(fixed)
    print(len(g),check.counts(g),sorted(u),sorted(v))
def find():
    from pysat.solvers import Solver
    from pysat.card import CardEnc
    sys.path.insert(0,str(D.parents[1]/'phase74'))
    from canonical import add
    t=time.process_time()
    edges,cols,faces=model.cube(8)
    cs=[[-k for k in s]for s in faces];nv=add(8,edges,faces,1024,cs,[0]*8)
    for x in [0,3,6]:
        u=edges.index((x,x+128))+1;cs.append([-u])
        for f in faces:
            if u not in f:continue
            v,=[k for k in f if k!=u and k in cols[7]]
            if edges[v-1][0] not in (1,4,7):cs.append([-k for k in f if k!=u])
    for row in cols:
        f=CardEnc.atleast(row,65,top_id=nv,encoding=3);nv=f.nv;cs+=f.clauses
        s=[k if edges[k-1][0].bit_count()%2==0 else -k for k in row]
        f=CardEnc.atleast(s,64,top_id=nv,encoding=3);nv=f.nv;cs+=f.clauses
    with Solver(name='g4',bootstrap_with=cs)as sol:
        sol.conf_budget(45000)
        sol.set_phases([k if x.bit_count()%2==0 else -k for k,(x,y) in enumerate(edges,1)])
        status=sol.solve_limited()
        print(status,sol.accum_stats())
        if status:
            labels=set(sol.get_model())
            pairs=[e for k,e in enumerate(edges,1)if k in labels]
            valid(pairs)
            (D/'counter.edges').write_text(''.join(f'{x} {y}\n'for x,y in pairs))
    print(time.process_time()-t)
if __name__=="__main__":
    if '--find'in sys.argv:find()
    else:valid([tuple(map(int,s.split()))for s in (D/'counter.edges').read_text().splitlines()])
