"""Direct fixed-syndrome relaxation on physical edges, with an optional deletion role."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,gzip,hashlib,json,os,sys,time

HERE=Path(__file__).resolve().parent
PROJECT=HERE.parents[2]
if os.name=='nt':sys.path.insert(0,str(PROJECT/'proof/.deps'))

edges=[8*v+i for v in range(256) for i in range(8) if not (v>>i)&1]
def ep(e):return (e//8,e//8 ^ (1<<(e%8)))
def star(x):return [8*(x&~(1<<i))+i for i in range(8)]
faces=[(8*x+i,8*x+j,8*(x^(1<<i))+j,8*(x^(1<<j))+i) for x in range(256)
       for i,j in combinations(range(8),2) if not x&((1<<i)|(1<<j))]
assert len(edges)==1024 and len(faces)==1792
def readrow(index):
    return list(map(int,gzip.decompress((HERE.parents[1]/'phase56/ledger/remaining.txt.gz').read_bytes()).splitlines()[index].split()))

class CNF:
    def __init__(self,constant=257):
        self.n=constant;self.one=constant;self.cl=[[self.one]];self.cache={}
        self.journal=[]
    def var(self):
        self.n+=1;return self.n
    def AND(self,ls):
        ls=tuple(sorted(set(ls)-{self.one}))
        if -self.one in ls or any(-l in ls for l in ls):return -self.one
        if not ls:return self.one
        if len(ls)==1:return ls[0]
        if ls in self.cache:return self.cache[ls]
        t=self.var();self.cache[ls]=t
        self.journal.append(('and',t,ls))
        self.cl.extend([[-t,l] for l in ls]);self.cl.append([t]+[-l for l in ls]);return t
    def OR(self,ls):return -self.AND([-l for l in ls])
    def cap(self,ls,b):
        stripped=[l for l in ls if abs(l)!=self.one]
        b-=ls.count(self.one)
        if b<0:self.cl.append([]);return
        if b>=len(stripped):return
        if b==0:self.cl.extend([[-l] for l in stripped]);return
        prefix=[]
        for lit,weight in Counter(stripped).items():
            if weight>b:
                self.cl.append([-lit])
                continue
            limit=min(b,len(prefix)+weight)
            nxt=[self.var() for _ in range(limit)]
            self.journal.append(('prefix',lit,weight,tuple(prefix),tuple(nxt)))
            self.cl.append([-lit,nxt[weight-1]])
            for j,t in enumerate(prefix,1):
                self.cl.append([-t,nxt[j-1]])
                self.cl.append([-lit,-t,nxt[j+weight-1]] if j+weight<=b else [-lit,-t])
            prefix=nxt
    def thresholds(self,ls):
        # The j-th output is true iff at least j+1 of these eight inputs are true.
        out=[]
        for l in ls:
            tail=l;nexts=[]
            for x in out:
                nexts.append(self.OR([tail,x]));tail=self.AND([tail,x])
            out=nexts+[tail]
        return out
    def charge(self,ls,bmax=15,mode='all'):
        th=self.thresholds(ls);cost=[]
        for j in range(1,6):
            if mode!='high':cost.extend([-th[5-j]]*min(bmax+1,j))
            if mode!='low' and 6+j<=8:cost.extend([th[5+j]]*min(bmax+1,j))
        return cost
    def extend_raw(self,selected):
        """Construct the universal extension used in the graph-to-CNF argument."""
        assert self.one==2049
        values=[False]*(self.n+1)
        for e in selected:values[e+1]=True
        values[self.one]=True
        def bit(l):return values[abs(l)] if l>0 else not values[-l]
        for rule in self.journal:
            if rule[0]=='and':
                _,t,ls=rule;values[t]=all(map(bit,ls))
            else:
                _,l,w,prior,nexts=rule
                partial=sum(values[t] for t in prior)+int(bit(l))*w
                for k,t in enumerate(nexts,1):values[t]=partial>=k
        return values

def make(index,role,radius=0,full_set=None,target=683,spins=True,roots_mode='empties',config=None):
    """Every satisfying actual cube of the named signature and role extends to this formula.

    Outside a coordinate square meeting the repair, the union and target are identical
    to the odd source.  Hence all union full/opposite squares and target empties/opposites
    can be read from this local list without any discarded cost.
    """
    T=readrow(index);switched=set(T);M={e for i,e in enumerate(T) if role is not None and role>>i&1};P=switched-M
    r=len(M);Fset=[f for f in faces if switched&set(f)];D=[f for f in Fset if len(switched&set(f))%2]
    full=([f for f in Fset if M&set(f) and len(P&set(f))%2] if role is not None else
          [f for f in Fset if len(switched&set(f))>=2])
    empty=[f for f in D if role is None or not P&set(f)]
    budget=len(full)-3*r-(3*target-2048)
    config=config or {}
    C=CNF() if spins else CNF(2049)
    if budget<0:C.cl.append([]);return C,{}
    raw={}
    def get(e):
        if e not in raw:
            if not spins:
                raw[e]=e+1
                return raw[e]
            x,y=ep(e);a=x+1;b=y+1;v=C.var()
            # v = 1 iff the two endpoint spins agree; negate for the reference signs.
            C.cl.extend([[-a,-b,v],[a,b,v],[a,-b,-v],[-a,b,-v]])
            base=(x&((1<<(e%8))-1)).bit_count()%2
            raw[e]= -v if base ^ (e in switched) else v
        return raw[e]
    if role is not None:
        for e in T:C.cl.append([get(e) if e in P else -get(e)])
    def tgt(e):return get(e)
    def uni(e):return C.one if e in switched else get(e)
    if not spins:
        # Parity of the actual target on each represented physical square.
        for f in Fset:
            if 'parity' in config and f not in config['parity']:continue
            odd=(len(switched&set(f))+1)%2
            for pattern in range(16):
                if pattern.bit_count()%2!=odd:
                    C.cl.append([-get(e) if pattern>>j&1 else get(e) for j,e in enumerate(f)])
    def facefun(f,fn):
        a,b,c,d=map(fn,f)
        return C.OR([C.AND([a,d,-b,-c]),C.AND([b,c,-a,-d])])
    for f in D:
        if 'no_full' not in config or f in config['no_full']:C.cl.append([-get(e) for e in f])
    FU=[C.AND([uni(e) for e in f]) for f in full]
    ZG=[C.AND([-tgt(e) for e in f]) for f in empty]
    OU=[facefun(f,uni) for f in Fset if 'ou' not in config or f in config['ou']]
    OG=[facefun(f,tgt) for f in D if 'og' not in config or f in config['og']]
    roots={v for e in switched for v in ep(e)}
    if roots_mode=='empties':roots.update(v for f in empty for e in f for v in ep(e))
    for _ in range(radius):roots.update({v^(1<<j) for v in roots for j in range(8)})
    QU=[];QG=[]
    for v in sorted(roots):
        if 'qu' not in config or v in config['qu']:
            QU+=C.charge([uni(e) for e in star(v)],budget,config.get('charge_style','all'))
        if 'qg' not in config or v in config['qg']:
            QG+=C.charge([tgt(e) for e in star(v)],len(empty))
    deleted=[] if role is not None else [-get(e) for e in T for _ in range(3)]
    if config.get('union',True):C.cap(QU+OU+[-l for l in FU]+deleted,budget)
    if config.get('target',True):C.cap(QG+OG+[-l for l in ZG],len(empty)-(3*target-2048))
    if full_set is not None:
        for i,l in enumerate(FU):C.cl.append([l if i in full_set else -l])
    if spins:C.cl.append([-1])
    return C,dict(r=r if role is not None else 'variable',eligible_full=len(full),eligible_empty=len(empty),budget=budget,
                  charge_vertices=len(roots),physical_edges=len(raw),target=target)

def run():
    from pysat.solvers import Glucose4
    p=argparse.ArgumentParser();p.add_argument('index',type=int);p.add_argument('role',type=int,nargs='*')
    p.add_argument('--radius',type=int,default=0);p.add_argument('--target',type=int,default=683)
    p.add_argument('--budget',type=int,default=1500);p.add_argument('--raw',action='store_true')
    p.add_argument('--endpoints',action='store_true');a=p.parse_args()
    for m in a.role or [None]:
        st=time.process_time();c,meta=make(a.index,m,a.radius,target=a.target,spins=not a.raw,roots_mode='endpoints' if a.endpoints else 'empties')
        with Glucose4(bootstrap_with=c.cl) as solver:
            solver.conf_budget(a.budget);s=solver.solve_limited();stat=solver.accum_stats()
        print(a.index,m,meta,c.n,len(c.cl),s,stat['conflicts'],round(time.process_time()-st,4),flush=True)
if __name__=='__main__':run()
