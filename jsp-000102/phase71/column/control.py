"""Exact 299-edge positive control, also checking the disjunctive CNF."""
from multiple import *
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true')
    a=p.parse_args()
    file=D/'q7-299.edges';r=D/'control.json'
    if a.record:
        rows=[tuple(map(int,l.split()))for l in (J/'phase68/next12/h12-300.edges').read_text().splitlines()]
        rows.remove(next((x,y)for x,y in rows if y-x==64))
        file.write_bytes(''.join(f'{x} {y}\n'for x,y in rows).encode())
    rows=[tuple(map(int,l.split()))for l in file.read_text().splitlines()]
    g=set(rows)
    assert len(g)==len(rows)==299
    assert all(0<=x<y<128 and (x^y).bit_count()==1 for x,y in g)
    counts=[sum(x^y==1<<j for x,y in rows)for j in range(7)]
    assert counts[-1]==51
    h=sum(1<<x for x in range(64)if (x,x+64)not in g)
    hist=[0]*5
    for x in range(128):
        for i,j in itertools.combinations([1<<k for k in range(7)if not x>>k&1],2):
            sq=[(x,x+i),(x,x+j),(x+i,x+i+j),(x+j,x+i+j)]
            hist[sum(b in g for b in sq)]+=1
    assert hist[4]==0 and sum(hist)==672
    q=counts[:-1];q2=q.copy()
    q2[q.index(min(q))]+=1;q2[q.index(max(q))]-=1
    nv,c,gates=formula(h,[q2,q],target=248)
    bits=[(x+s,x+s+2**i) in g for x in range(64)for i in range(6)if not (x>>i&1)for s in (0,64)]
    if a.record:
        from pysat.solvers import Solver
        with Solver(name='cadical195',bootstrap_with=c)as so:
            assert so.solve(assumptions=[k if y else -k for k,y in enumerate(bits,1)])
            model=sum(1<<k for k in so.get_model()if k>0)
    else:model=int(json.loads(r.read_bytes())['model'],16)
    yes=lambda k:bool(model>>abs(k)&1)==(k>0)
    assert [yes(i)for i in range(1,385)]==bits
    assert [yes(i)for i in gates]==[False,True]
    assert all(any(yes(t)for t in row)for row in c)
    ans=dict(edges=299,sha=sha(file.read_bytes()),columns=counts,holes=hex(h),squares=hist,
             variables=nv,clauses=len(c),alternative=q2,model=hex(model))
    if a.record:r.write_text(json.dumps(ans,indent=2)+'\n')
    else:assert json.loads(r.read_bytes())==ans
    print(299,counts,hist,nv,len(c))
if __name__=='__main__':main()

