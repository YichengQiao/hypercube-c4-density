"""Compact CNF for the preferred Hall normal form with physical edge variables."""
import argparse,hashlib,itertools,json,sys,time
from pathlib import Path
import check
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/"phase56/decision-a"))
import model

class CNF:
    def __init__(self,n=0,cs=None):
        self.n=n;self.cs=cs if cs is not None else []
    def var(self):
        self.n+=1;return self.n
    def add(self,*lits):self.cs.append(lits)
    def agree(self,m,a,b):
        for u,v in zip(a,b):
            self.add(-m,-u,v);self.add(-m,u,-v)
    def increment(self,low):
        # high=low+1; no wrap. Each missing site's two blockers have adjacent ranks.
        self.add(*[-z for z in low])
        high=[-low[0]];c=low[0]
        for i,y in enumerate(low[1:],1):
            t=self.var()
            self.add(-c,-y,-t);self.add(c,y,-t);self.add(-c,y,t);self.add(c,-y,t)
            if i<len(low)-1:
                z=self.var()
                self.add(-z,c);self.add(-z,y);self.add(-c,-y,z);c=z
            high.append(t)
        return high
    def atleast(self,lits,k):
        # Binary sum followed by a lower-bound comparator. When the upper
        # bits match k, a bit set in k must also be set in the sum.
        ctr=model.Counter(self.n);bits=ctr.add(lits)
        self.n=ctr.top;self.cs+=ctr.clauses
        assert 0<=k<=len(lits)
        for j,x in enumerate(bits):
            if k>>j&1:
                self.add(x,*[-bits[t]if k>>t&1 else bits[t]for t in range(j+1,len(bits))])
    def forest(self,pairs,maximum):
        # pairs[u] = [(right_site, guard literals),...]. Site u is inactive if u is true.
        bits=max(1,maximum.bit_length());rank={};used={}
        for u,row in pairs.items():
            low=[self.var()for _ in range(bits)];high=self.increment(low)
            main=[];secondary=[]
            for v,guard in row:
                if v not in rank:
                    rank[v]=[self.var()for _ in range(bits)];used[v]=[]
                a,b=self.var(),self.var();main.append(a);secondary.append(b);used[v].append(a)
                for m in [a,b]:
                    self.add(-m,-u)
                    for h in guard:self.add(-m,h)
                self.agree(a,high,rank[v]);self.agree(b,low,rank[v])
            self.add(u,*main);self.add(u,*secondary)
        for lst in used.values():
            for a,b in itertools.combinations(lst,2):self.add(-a,-b)

def extend(n,profile,edges,cols,faces,nv,cs,pat=None):
    """Append to cs using 1-based indices in edges. Requires exact profile on input."""
    assert n%2==0 and n>=2
    pat=[0]*n if pat is None else pat
    column={u:d for d,row in enumerate(cols) for u in row}
    rows={u:[] for u,(a,b) in enumerate(edges,1)if a.bit_count()%2==pat[column[u]]}
    for f in faces:
        for u in f:
            if u in rows:
                peers=[v for v in f if v!=u]
                v,=[k for k in peers if column[k]==column[u]]
                assert v not in rows
                rows[u].append((v,peers))
    c=CNF(nv,cs)
    for d,col in enumerate(cols):
        p={u:rows[u]for u in col if u in rows}
        assert len(p)==2**(n-2)and all(len(w)==n-1 for w in p.values())
        minimum=(profile[d]+1)//2
        c.atleast(list(p),minimum)
        if profile[d]>=len(p):c.forest(p,len(p)-minimum)
    return c.n

def build(n,profile,pat=None):
    nv,cs,*_=model.compact(n,profile)
    nv=extend(n,profile,*model.cube(n),nv,cs,pat)
    return nv,cs

def controls():
    from pysat.solvers import Solver
    def run(cs,assumptions=()):
        with Solver(name='g4',bootstrap_with=cs)as sol:return sol.solve(assumptions=list(assumptions))
    c=CNF(15)
    c.forest({i+1:[(j,[4+4*i+j])for j in range(4)] for i in range(3)},3)
    acc=0
    with Solver(name='g4',bootstrap_with=c.cs)as sol:
        for mask in range(4096):
            adj={r:{j for j in range(4)if mask>>(4*r+j)&1}for r in range(3)}
            wanted=not check.hall(adj)[0]
            assert sol.solve(assumptions=[-1,-2,-3]+[(k+4)*(1 if mask>>k&1 else -1) for k in range(12)])==wanted
            acc+=wanted
    pos=neg=0
    for q in itertools.combinations_with_replacement(range(4,9),4):
        nv,cs,*_=model.compact(4,q);want=run(cs)
        for pat in [[0]*4,[0,1,1,0]]:
            assert run(build(4,q,pat)[1])==want
        if want:pos+=1
        else:neg+=1
    # For the cycle test use the marked column alone to avoid the majority
    # guard explaining a negative answer. All physical edge literals are fixed.
    es,cols,fs=model.cube(8)
    cyc=[0,1,3,7,6,4]
    ends={(x,x+128)for x in range(128)if x not in cyc[::2]}
    for a,b in zip(cyc,cyc[1:]+cyc[:1]):
        for s in [0,128]:ends.add(tuple(sorted((a+s,b+s))))
    c=CNF(len(es),[[-x for x in f]for f in fs])
    by={u:[]for u in cols[-1]if es[u-1][0].bit_count()%2==0}
    for f in fs:
        for u in f:
            if u in by:
                guard=[k for k in f if k!=u];v,=[k for k in guard if k in cols[-1]]
                by[u].append((v,guard))
    c.forest(by,3)
    assume=lambda pairs:[i if p in pairs else -i for i,p in enumerate(es,1)]
    assert not run(c.cs,assume(ends))
    assert run(c.cs,assume(ends.symmetric_difference({(x,x+128)for x in cyc})))
    hashes=[]
    for name in ("A682","nonodd"):
        lines=(D.parents[1]/"phase74/walk"/(name+".edges")).read_text().splitlines()
        edges={tuple(map(int,l.split()))for l in lines}
        g={check.edge(x,(x^y).bit_length()-1)for x,y in edges}
        for i in range(8):
            if sum(2*check.signs(k)-1 for k in g if k%8==i)>0:g=check.flip(g,i)
        adj=check.inspect(g)
        assert len(g)==682
        assert all(not check.hall({k:v for k,v in adj.items()if k%8==d and not check.signs(k)})[0]for d in range(8))
        pairs={(k//8,k//8^(1<<(k%8))) for k in g}
        nv,cs=build(8,check.counts(g))
        fixed=assume(pairs)
        with Solver(name='g4',bootstrap_with=cs+[[v]for v in fixed])as sol:
            assert sol.solve()
            assignment=set(sol.get_model())
            assert all(v in assignment for v in fixed)and all(any(v in assignment for v in f) for f in cs)
        hashes.append(hashlib.sha256(bytes(int(u in g)for u in range(2048))).hexdigest())
    return dict(accepted3x4=acc,profiles4=[pos,neg],physical682=hashes)

def main(o):
    start=time.process_time();nv,cs=build(8,model.PROFILE)
    raw=model.dimacs(nv,cs)
    info=dict(variables=nv,clauses=len(cs),bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
    if o.emit:o.emit.write_bytes(raw)
    if o.probe:
        from pysat.solvers import Solver
        with Solver(name='g4',bootstrap_with=cs)as sol:
            sol.conf_budget(10000)
            status=sol.solve_limited()
            if status:
                es=model.cube(8)[0]; ss=set(sol.get_model())
                pairs=[e for i,e in enumerate(es,1)if i in ss]
                graph={check.edge(x,(x^y).bit_length()-1) for x,y in pairs}
                check.inspect(graph);assert check.counts(graph)==list(model.PROFILE)
                print(pairs)
            print(json.dumps(dict(formula=info,budget=10000,status=str(status),stats=sol.accum_stats(),cpu_seconds=time.process_time()-start)))
        return
    obj=dict(checked=dict(formula=info,controls=controls()),cpu_seconds=time.process_time()-start)
    print(json.dumps(obj,indent=2))
    f=D/'forest.json'
    if o.record:f.write_text(json.dumps(obj,indent=2)+'\n')
    else:assert obj['checked']==json.loads(f.read_text())['checked']
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--emit',type=Path);a.add_argument('--probe',action='store_true');a.add_argument('--record',action='store_true')
    main(a.parse_args())
