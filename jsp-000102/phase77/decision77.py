"""Eight simultaneous high shores, no Hall or facet normalization."""
from pathlib import Path
import sys,itertools,argparse
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase75'))
from decision75 import model,runner
from pysat.solvers import Solver
def ge(c,w,k):
    if k<0:return
    if k>=2**len(w):c.clauses.append([]);return
    hi=[]
    for i in reversed(range(len(w))):
        if k&(1<<i):c.clauses.append([*hi,w[i]])
        else:hi.append(w[i])
def piece(c,x,y,z):
    def both(i,j):
        c.top+=1;b=c.top
        c.clauses.extend([[-b,i],[-b,j],[b,-i,-j]])
        return b
    t=both(x,y)
    return t,both(t,z),both(-t,z)
def word(c,entries):
    groups=[list(bucket) for bucket in zip(*entries)]
    for i,g in enumerate(groups):
        while len(g)>1:
            v=tuple(g.pop()for _ in range(min(len(g),3)))
            g.append(c.gate(v,False))
            if len(groups)==i+1:groups.append([])
            groups[i+1].append(c.gate(v,True))
    return [a[0]for a in groups]
def build(n,profile,score):
    ed,cols,f=model.cube(n);N,R,_,_=model.compact(n,profile)
    h=runner.sha(model.dimacs(N,R));c=model.Counter(N)
    ids={k:i for i,k in enumerate(ed,1)}
    for j in range(n):
        d=1<<j
        gates=[piece(c,ids[u,u+d],ids[v,v+d],i)for i,(u,v) in enumerate(ed,1) if not ((u|v)&d)]
        assert len(gates)==(n-1)*(1<<(n-2))
        ge(c,word(c,gates),score-2*profile[j])
    return c.top,R+c.clauses,h,ed,cols,f
def scores(n,G):
    ed,_,_=model.cube(n)
    for k in range(n):
        d=1<<k;T=set(t for x,y in G if y-x==d for t in (x,y))
        sides=[len(T),len(T)]
        for u,v in ed:
            if (v-u)!=d:
                sides[bool(u&d)]+=4*((u,v)in G)+(u in T and v in T)*(1-2*((u,v)in G))
        yield sides
def translate(n,G):
    flip=sum(1<<i for i,(a,b)in enumerate(scores(n,G))if a<b)
    return {tuple(sorted((x^flip,y^flip)))for x,y in G}
def check():
    ed,cols,f=model.cube(3)
    tests=0
    for k in range(9):
        c=model.Counter(6)
        ge(c,word(c,[piece(c,1,2,3),piece(c,4,5,6)]),k)
        with Solver(name='g4',bootstrap_with=c.clauses)as s:
            for a in itertools.product([0,1],repeat=6):
                z=sum(4*a[j+2]+a[j]*a[j+1]*(1-2*a[j+2])for j in [0,3])
                assert s.solve(assumptions=[i if x else -i for i,x in enumerate(a,1)])==(z>=k)
                tests+=1
    for b in range(4096):
        G={e for i,e in enumerate(ed)if b>>i&1}
        if any(all(ed[i-1]in G for i in r)for r in f):continue
        assert all(a>=2*len(G) for a,_ in scores(3,translate(3,G)))
    G=translate(8,{tuple(map(int,row.split()))for row in (D.parent/'phase76/outside/best.edges').read_text().splitlines()})
    assert len(G)==682
    _,R,_,ed,cols,f=build(8,[sum(v-u==1<<i for u,v in G) for i in range(8)],1364)
    with Solver(name='g4',bootstrap_with=R)as s:
        assert s.solve(assumptions=[i if e in G else -i for i,e in enumerate(ed,1)])
    assert tests==576
def cases():
    n,cs,h,ed,c,fs=build(8,model.PROFILE,1366)
    b=model.dimacs(n,cs)
    yield dict(twelve_axes=0,variables=n,clauses=len(cs),bytes=len(b),sha256=runner.sha(b),
               parent_sha256=h,score_floor=1366,gate_tests=576),b,cs,ed,c,fs
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true');p.add_argument('--emit',type=Path)
    check();runner.D=D;runner.cases=cases;runner.run(p.parse_args())
