"""A bounded physical SAT test for the 5-cube crossing mask used in stage 63."""
import argparse
import itertools
import json
import os
from pathlib import Path
import sys
import time
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

HERE=Path(__file__).resolve().parent
H=18575904


def make(target, strengthen, split=None, *, holes=H, pair=True):
    vertices=range(32)
    edges=[(x,x+(1<<d)) for d in range(5) for x in vertices if not(x>>d & 1)]
    active=[not ((holes>>x | holes>>y)&1) for x,y in edges]
    cnf=[]; aux=160
    loss=[]
    for i,act in enumerate(active,1):
        x,y=i,i+80
        if act:
            aux+=1
            cnf.extend(([-x,-y],[x,y,aux],[-x,-aux],[-y,-aux]))
            loss.append([aux])
        else:
            loss.append([-x,-y])
    def rate(ids,typ,k):
        nonlocal aux
        f=getattr(CardEnc,typ)(ids,k,top_id=aux,encoding=EncType.seqcounter)
        cnf.extend(f.clauses);aux=max(aux,f.nv)
    caps={2:None}
    if strengthen:
        sys.path.insert(0,str(HERE.parent/'transfer'))
        from local import orbits
        for d in (3,4):
            rec=json.loads((HERE.parent/'transfer'/f'd{d}.json').read_bytes())['rows']
            val={m:w[0] for m,w,_ in rec}
            caps[d]=[val[j] for _,j in sorted(orbits(d).items())]
    bounds=[]
    for nd in (2,3,4):
        for axes in itertools.combinations(range(5),nd):
            bits=sum(1<<i for i in axes)
            for base in vertices:
                if base&bits:continue
                ix=[i for i,(x,y) in enumerate(edges) if x&~bits==base and y&~bits==base]
                if nd==2:
                    assert len(ix)==4
                    for offs in (1,81):
                        cnf.append([-(offs+i) for i in ix])
                if strengthen:
                    hole=sum(1<<z for z in range(1<<nd) if (holes>>(base+sum((z>>i&1)<<k for i,k in enumerate(axes))))&1)
                    if nd==2:k=4 if not hole else 6
                    else:k=caps[nd][hole]
                    ls=[l for j in ix for l in loss[j]]
                    if len(ls)>k:bounds.append((ls,len(ls)-k))
    for xs,k in bounds:rate(xs,"atleast",k)
    all_loss=sum(loss,[])
    rate(all_loss,"atmost",len(all_loss)-target)
    if split is not None:
        rate(list(range(1,81)),"atleast",split)
        if pair:rate(list(range(81,161)),"atleast",target-split)
    return cnf,aux,edges


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--solver",default="g4")
    p.add_argument("--budget",type=int,default=3000);p.add_argument("--target",type=int,default=107)
    p.add_argument("--strengthen",action="store_true")
    p.add_argument("--split",type=int,choices=(54,55,56,57))
    p.add_argument("--bottom-only",action="store_true")
    args=p.parse_args()
    t=time.process_time()
    cnf,n,_=make(args.target,args.strengthen,args.split,pair=not args.bottom_only)
    with Solver(name=args.solver,bootstrap_with=cnf) as sol:
        sol.conf_budget(args.budget);result=sol.solve_limited()
        print(json.dumps(dict(solver=args.solver,result=result,vars=n,clauses=len(cnf),**sol.accum_stats(),cpu_s=round(time.process_time()-t,4))))

