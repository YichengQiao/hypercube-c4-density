"""Fresh A model, no lex leaders. Add only exact-triggered facet conditions."""
import canonical as c
from pysat.card import ITotalizer
import importlib.util
spec=importlib.util.spec_from_file_location('runner71',c.J/'phase71/decision.py')
engine=importlib.util.module_from_spec(spec);spec.loader.exec_module(engine)
def gate(n,cs,H,U,h,m):
    def ge(bits,at):
        nonlocal n
        with ITotalizer(lits=bits,ubound=at-1,top_id=n)as r:
            n=r.top_id;cs.extend(r.cnf.clauses)
            return r.rhs[at-1]
    no=lambda L:[-i for i in L]
    a,b=ge(H,h),ge(no(H),len(H)-h)
    for row in U:cs.append([-a,-b,-ge(no(row),len(row)-m+1)])
    return n
def control():
    cs=[];gate(8,cs,[1,2,3,4],[[5,6,7,8]],3,2)
    with c.Solver(name='glucose4',bootstrap_with=cs)as sol:
        for v in c.itertools.product([False,True],repeat=8):
            want=sum(v[:4])!=3 or sum(v[4:])>=2
            assert sol.solve(assumptions=[i if x else -i for i,x in enumerate(v,1)])==want
def cases():
    edges,cols,fs,cs,_,v=c.build('A')
    assert v==c.json.loads((c.D/'canonical.json').read_bytes())['checked']['A']
    n=v['variables']
    for i,s in c.itertools.product(range(1,8),range(2)):
        def part(j):return [e for e in cols[j]if (edges[e-1][0]>>i)&1==s]
        n=gate(n,cs,part(0),[part(j) for j in range(1,8)if i!=j],51,38)
    raw=c.model.dimacs(n,cs)
    info=dict(twelve_axes=0,variables=n,clauses=len(cs),bytes=len(raw),sha256=engine.sha(raw),
              parent_sha256=v['sha256'],conditional_pairs=84,controls=256)
    yield info,raw,cs,edges,cols,fs
if __name__=='__main__':
    parser=c.argparse.ArgumentParser()
    parser.add_argument('--record',action='store_true')
    parser.add_argument('--emit',type=c.Path)
    control();engine.D=c.D;engine.cases=cases;engine.run(parser.parse_args())
