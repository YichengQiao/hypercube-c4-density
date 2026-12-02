"""Check each new predicate by fixing real edges and independently computing its truth value."""
from itertools import combinations
import json,sys,time
from threading import Timer
from encode import P,make,extension
try:
    from pysat.solvers import Glucose4
except ImportError:
    sys.path.insert(0,str(P.parents[2]/'proof'/'.deps'))
    from pysat.solvers import Glucose4

def edges(n):
    return [(v,w) for v,w in combinations(range(1<<n),2) if (v^w).bit_count()==1]
def mask_counts(n,G,axis):
    rest=[d for d in range(n) if d!=axis]
    missing={sum(((v>>j)&1)<<k for k,j in enumerate(rest)) for v,w in edges(n)
             if (v^w)==1<<axis and (v,w) not in G}
    def extra(mask):
        holes={v^mask for v in missing}
        return sum(y not in holes and any((x&y)==y for x in holes) for y in range(1<<(n-1)))
    return (extra(0),extra((1<<(n-1))-1))

def stars(n,G):
    degrees=[0]*(1<<n)
    for x,y in G:degrees[x]+=1;degrees[y]+=1
    selected={x for x,v in enumerate(degrees) if v==n}
    L=sum((x,y) in G for x,y in combinations(sorted(selected),2))
    return len(selected),L
def wanted(c,rule,excess,h,links,lower):
    ok1=c=='none' or (excess[0]>=lower and (c=='forward' or excess[1]>=lower))
    ok2=rule not in ('both','atmost3') or h<=3
    ok3=rule not in ('both','three-independent') or h!=3 or links==0
    return ok1 and ok2 and ok3
def consume(s,es,G):
    return s.solve(assumptions=[j if e in G else -j for j,e in enumerate(es,1)])
def main(record):
    begin=time.process_time();result={}
    # Exhaust all 4096 actual Q3 edge masks. The nontrivial closure threshold here is two.
    n=3;es=edges(n);modes=[('none','atmost3'),('none','three-independent'),('forward','none'),
                            ('both','none'),('both','both')]
    tally=[0]*len(modes)
    solvers=[Glucose4(bootstrap_with=extension(n,len(es),1,c,b,2)[1]) for c,b in modes]
    try:
        for bits in range(1<<len(es)):
            G={e for j,e in enumerate(es) if bits>>j&1}
            a=mask_counts(n,G,1);h,m=stars(n,G)
            for k,((c,b),s) in enumerate(zip(modes,solvers)):
                ans=consume(s,es,G);assert ans==wanted(c,b,a,h,m,2);tally[k]+=ans
    finally:
        for s in solvers:s.delete()
    result['Q3']=[[c,b,v] for (c,b),v in zip(modes,tally)]
    # Actual threshold five, all Q4 crossing truth tables, every axis.
    es=edges(4);all_out=[]
    for axis in range(4):
        col=[x for x in es if (x[0]^x[1])==1<<axis]
        ans=[0,0]
        for k,c in enumerate(['forward','both']):
            with Glucose4(bootstrap_with=extension(4,len(es),axis,c,'none',5)[1]) as s:
                for bits in range(256):
                    G={e for j,e in enumerate(col) if bits>>j&1}
                    d=mask_counts(4,G,axis)
                    accepted=consume(s,es,G)
                    assert accepted==wanted(c,'none',d,0,0,5)
                    ans[k]+=accepted
        all_out.append(ans)
    result['Q4_columns']=all_out
    # Direction-zero mask controls on Q8 with realistic cardinality and exact boundary values 4/5.
    es=edges(8);E=set(es);col=[e for e in es if e[0]^e[1]==1]
    group={'near-A':{tuple(map(int,l.split())) for l in (P.parent/'layers'/'best-z9.edges').read_bytes().splitlines()}}
    for name,sites in [('pair',[0,1]),('three-adj',[0,1,3]),('three-independent',[0,3,5]),('four',[0,3,5,6])]:
        group[name]={e for e in E if set(e)&set(sites)}
    # The downset {0,...,38} plus a maximal element y produces |closure|-40. Find deterministic 4 and 5 witnesses.
    for target in (4,5):
        base=set(range(39))
        for y in range(39,128):
            M=base|{y}
            if sum(any(x&v==v for x in M) for v in range(128))-len(M)==target:
                group[f'boundary-{target}']={e for e in col if e[0]//2 not in M}
                break
        assert f'boundary-{target}' in group
    physical={}
    for name,G in group.items():
        d=mask_counts(8,G,0);h,m=stars(8,G);accept=[]
        for c,b in [('forward','none'),('both','none'),('none','atmost3'),('none','three-independent'),('both','both')]:
            with Glucose4(bootstrap_with=extension(8,1024,0,c,b,5)[1]) as s:
                got=consume(s,es,G);assert got==wanted(c,b,d,h,m,5)
                accept.append(got)
        physical[name]=dict(excess=d,full_vertices=h,full_pairs=m,projected=accept)
    result['Q8']=physical
    result=json.loads(json.dumps(result));cost=round(time.process_time()-begin,4);dest=P/'check.json'
    if record:dest.write_text(json.dumps(dict(checked=result,cpu=cost),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==result
    print(result['Q3'],result['Q4_columns'],cost)

def probe(seconds,record):
    raw,facts=make();start=time.process_time();wall=time.monotonic()
    with Glucose4(bootstrap_with=[list(map(int,l.split()[:-1])) for l in raw.splitlines()[1:]]) as s:
        t=Timer(seconds,s.interrupt);t.daemon=True;t.start()
        try:answer=s.solve_limited(expect_interrupt=True)
        finally:t.cancel();t.join()
        out=dict(status={None:'UNKNOWN',True:'SAT',False:'UNSAT-without-proof'}[answer],solver='Glucose4',seconds=seconds,
                 cpu=round(time.process_time()-start,4),elapsed=round(time.monotonic()-wall,4),
                 sha256=facts['sha256'],statistics=s.accum_stats())
        if answer:
            model=set(s.get_model());G={e for j,e in enumerate(edges(8),1) if j in model}
            dirs=[sum(x^y==1<<i for x,y in G) for i in range(8)]
            assert dirs==[88]+[85]*7
            assert all(not {(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)}<=G
                       for x in range(256) for a,b in combinations([1<<i for i in range(8) if not x>>i&1],2))
            out['edges']=sorted(G)
    if record:(P/'probe.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--probe',type=float)
    args=p.parse_args();probe(args.probe,args.record) if args.probe else main(args.record)
