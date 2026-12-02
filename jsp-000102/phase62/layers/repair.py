"""Reoptimize both shores and connectors together in bounded SAT neighborhoods."""
import argparse
import collections
import json
import random
import sys
import subprocess
import time
from itertools import combinations
from pathlib import Path
P=Path(__file__).resolve().parent
try:
    from pysat.solvers import Glucose4
    from pysat.card import CardEnc,EncType
except ImportError:
    sys.path.insert(0,str(P.parents[2]/'proof'/'.deps'))
    from pysat.solvers import Glucose4
    from pysat.card import CardEnc,EncType

E=sorted((x,x+(1<<i)) for x in range(256) for i in range(8) if not x>>i&1)
idx={e:k for k,e in enumerate(E)}
Q=[tuple(idx[e] for e in [(v,v+a),(v,v+b),(v+a,v+a+b),(v+b,v+a+b)]) for v in range(256)
   for a,b in combinations([1<<i for i in range(8) if not v>>i&1],2)]
INC=[[k for k,S in enumerate(Q) if e in S] for e in range(1024)]
COL=[[u for u,(x,y) in enumerate(E) if (x^y)==1<<i] for i in range(8)]
def get(f):return {idx[tuple(map(int,line.split()))] for line in f.read_bytes().splitlines()}
def squares(G):return [sum(e in G for e in S) for S in Q]
def update(g,rng,iteration):
    occ=squares(g);f=occ.count(4);z=occ.count(0)
    zero=[S for k,S in enumerate(Q) if occ[k]==0]
    rng.shuffle(zero)
    lock={e for S in zero[:9] for e in S}
    part=set(); cap=12+iteration%12
    for c in COL:
        a=[e for e in c if e in g];b=[e for e in c if e not in g and e not in lock]
        # Release all current full-face edges, and preferentially release additions with few blockers.
        aa=[(sum(occ[k]==4 for k in INC[e])+rng.random()*0.85,e) for e in a]
        bb=[(-sum(occ[k]==3 for k in INC[e])+rng.random()*2.75,e) for e in b]
        part.update(e for _,e in sorted(aa,reverse=True)[:cap])
        part.update(e for _,e in sorted(bb,reverse=True)[:cap])
    offset=1024;rows=[]
    for c in COL:
        v=[e+1 for e in c if e in part]
        cards=CardEnc.equals(v,sum(e-1 in g for e in v),top_id=offset,encoding=EncType.cardnetwrk)
        offset=cards.nv;rows.extend(cards.clauses)
    detectors=[];fixed=0
    for S in Q:
        if any(e not in part and e not in g for e in S):continue
        var=[-(e+1) for e in S if e in part]
        if not var:
            fixed+=1;continue
        offset+=1;rows.append(var+[offset]);detectors.append(offset)
    slack=f-1-fixed
    if slack<0:return 'frozen',None
    rows.extend(CardEnc.atmost(detectors,slack,top_id=offset,encoding=EncType.cardnetwrk).clauses)
    with Glucose4(bootstrap_with=rows) as s:
        s.set_phases([e+1 if e in g else -(e+1) for e in sorted(part)])
        s.conf_budget(280)
        sol=s.solve_limited()
        if sol is None:return 'budget',None
        if not sol:return 'unsat',None
        model=set(s.get_model());ans=g.difference(part)|{e for e in part if e+1 in model}
    occ1=squares(ans)
    assert [len(ans.intersection(c)) for c in COL]==[88]+[85]*7
    assert occ1.count(0)>=9 and occ1.count(4)<f
    return 'sat',ans

def run(n,record):
    rng=random.Random(62007);start=time.process_time();wall=time.monotonic()
    best=get(P/'best-z9.edges');pool=[best];score=squares(best).count(4);log=[];stats=collections.Counter()
    for k in range(n):
        cur=best if k%4 else rng.choice(pool)
        st,g=update(cur,rng,k);stats[st]+=1
        if g is None:continue
        o=squares(g);d=sum((x%2)==0 for x in o);f=o.count(4);z=o.count(0)
        log.append([k,z,d,f])
        if f==0 or d>=53:
            pool.append(g)
            if f<score:best=g;score=f
        if f==0:break
    path=P/'repaired.edges'
    if record:path.write_text(''.join(f'{E[e][0]} {E[e][1]}\n' for e in sorted(best)))
    o=squares(best);facts=dict(trials=k+1,seed=62007,stats=dict(stats),events=log,occupancy=[o.count(i) for i in range(5)])
    dest=P/'repair.json'
    cost=dict(cpu=round(time.process_time()-start,3),wall=round(time.monotonic()-wall,3))
    if record:dest.write_text(json.dumps(dict(checked=facts,cost=cost),indent=1)+'\n')
    elif dest.exists():
        expected=json.loads(dest.read_bytes())['checked']
        if expected['trials']==k+1:assert expected==facts and get(path)==best
    print(facts,cost)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--trials',type=int,default=1)
    p.add_argument('--record',action='store_true')
    p.add_argument('--seconds',type=float,default=3)
    p.add_argument('--worker',action='store_true',help=argparse.SUPPRESS)
    args=p.parse_args()
    if args.worker:run(args.trials,args.record)
    else:
        cmd=[sys.executable,'-B',str(Path(__file__).resolve()),'--worker','--trials',str(args.trials)]
        if args.record:cmd.append('--record')
        try:
            subprocess.run(cmd,check=True,timeout=args.seconds)
        except subprocess.TimeoutExpired:
            print(f'UNKNOWN; subprocess stopped at {args.seconds} seconds')
