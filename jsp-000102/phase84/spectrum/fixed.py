"""Exact extension for one fixed opposite facet. Any UNSAT needs separate proof."""
from exact import *
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver

def far(r,z):
    return edges(r[:6]) | {(a+64,b+64)for a,b in edges(r[6:])} | {(x,x+64)for x in range(64)if z>>x&1}
def model(q,F):
    # Edge indices ordered by axis, increasing lower endpoint. Outer cut at 7.
    E={(x,x|1<<i):1+i*64+t for i in range(7)
        for t,x in enumerate(x for x in range(128)if not x>>i&1)}
    joins=list(range(449,577))
    n=576;cs=[]
    def fresh():
        nonlocal n
        n+=1
        return n
    def card(bits,lo,hi,guard=None):
        nonlocal n
        for sign,U in [(1,hi),(-1,len(bits)-lo)]:
            if U>=len(bits):continue
            C=CardEnc.atmost([sign*b for b in bits],U,top_id=n,encoding=EncType.totalizer)
            n=max(C.nv,n)
            cs.extend(C.clauses if not guard else [[-guard]+x for x in C.clauses])
    def block(axes=range(7),mask=0,base=0):
        return [v for (x,y),v in E.items() if (v-1)//64 in axes and x&mask==base]
    gates={v:[v]for v in E.values()if v>64}
    for i in range(7):
        for j in range(i):
            a,b=1<<i,1<<j
            for x in range(128):
                if x&(a|b):continue
                B=[E[x,x+a],E[x,x+b],E[x+a,x+a+b],E[x+b,x+a+b]]
                cs.append([-e for e in B])
                for e in B:
                    if e not in gates:continue
                    t=fresh();gates[e].append(t)
                    cs.extend([[-t,d]for d in B if d!=e])
    cs.extend(gates.values())
    cs.extend([[-joins[x],-joins[y],-E[x,y]] for x,y in sorted(F)])
    for i,a in enumerate([*q,51]):
        card(block([i]),a,a)
    card(joins,85,85)
    for h in (0,64):
        card(block(range(6),64,h),114,132)
    for i,a in enumerate(q):
        if a==38:
            card(block([6],1<<i,0),24,27)
        if a!=40:continue
        mask=1|1<<i
        for base in (0,1,1<<i,mask):
            hs=block([6],mask,base)
            L=block(set(range(1,6))-{i},mask,base)
            modes=[]
            for H,D in [(2,40),(3,42),(4,44)]:
                t=fresh();modes.append(t)
                card(hs,16-H,16-H,t)
                card(L,D-2,D,t)
            cs.append(modes)
    return E,joins,n,cs

def run(k,j,limit):
    s=cores.cpu()
    r,z=[(r,z)for r,zs in json.load(gzip.open(here/'exact.json.gz'))[str(k)]for z in zs][j]
    F=far(r,z);q=spec(k)
    E,J,n,cs=model(q,F)
    sha=hashlib.sha256(''.join(' '.join(map(str,c))+' 0\n' for c in cs).encode()).hexdigest()
    with Solver(name='cadical195',bootstrap_with=cs)as p:
        p.conf_budget(limit);answer=p.solve_limited()
        stats=p.accum_stats()
        if answer:
            yes=set(p.get_model())
            G={e for e,w in E.items()if w in yes}|{(x,x+128)for x,v in enumerate(J)if v in yes}|{(x+128,y+128)for x,y in F}
            fn=here/f'candidate-{k}-{j}.edges';fn.write_text(''.join(f'{x} {y}\n'for x,y in sorted(G)))
            assert len(G)==683
            for x,y in G:
                for i in range(8):
                    if (x,x+2**i)in G and (y,y+2**i)in G and x+2**i!=y:assert (x+2**i,y+2**i)not in G
    return dict(k=k,j=j,conf_budget=limit,vars=n,clauses=len(cs),body_sha256=sha,answer={None:'UNKNOWN',False:'UNSAT-unverified',True:'SAT'}[answer],stats=stats,cpu_s=cores.cpu()-s)
if __name__=='__main__':
    row=run(*map(int,sys.argv[1:4]));print(row)
    if '--record'in sys.argv:(here/('fixed-{k}-{j}.json'.format(**row))).write_text(json.dumps(row,indent=2)+'\n')
