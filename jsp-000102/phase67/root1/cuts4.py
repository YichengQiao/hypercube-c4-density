"""Project the exact conditional cell maximum onto eight actual joining bits at a time."""
from common import *
from extension import dimacs,elist,audit_edges
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from functools import cache
import diagram as dg
PROJ={}
def input_tables(keys):
    keys=sorted(keys);data=''.join(f'{w} {m} {caps[w][m]}\n' for w,m in keys).encode()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'cut';sp.run(['g++','-std=c++20','-O3','-march=native',HERE/'join.cpp','-o',exe],check=True)
        raw=sp.check_output([exe],input=data)
    assert len(raw)==len(keys)*65536
    return {k:raw[65536*j:65536*(j+1)] for j,k in enumerate(keys)}
@cache
def costs(w,m,scope):
    arr=PROJ[w,m];ms=[0]*256
    for j,c in enumerate(arr):
        if scope==0:h=j&255
        elif scope==1:h=j>>8
        elif scope==2:h=(j&15)|((j>>4)&240)
        else:h=((j>>4)&15)|((j>>8)&240)
        ms[h]=max(ms[h],c)
    return ms
def geom(h,tol):
    top,cs=dg.formula(h,0)
    for _,gap,terms in ts(1,h,tol):
        fees=[]
        for w,m,p,mp in terms:
            fs=list(range(top+1,top+gap+2));top+=len(fs);fees+=fs
            for scope,cols in enumerate([list(range(8)),list(range(8,16)),[0,1,2,3,8,9,10,11],[4,5,6,7,12,13,14,15]]):
                vs=[mp[24+x]+1 for x in cols]
                for pat,ub in enumerate(costs(w,m,scope)):
                    loss=caps[w][m]-ub
                    if loss<=0:continue
                    clause=[-v if (pat>>z)&1 else v for z,v in enumerate(vs)]
                    if loss>gap:cs.append(clause)
                    else:cs.append(clause+[fs[loss-1]])
            for k in range(1,len(fs)):cs.append([-fs[k],fs[k-1]])
        c=CardEnc.atmost(fees,gap,top_id=top,encoding=EncType.seqcounter)
        cs.extend(c.clauses);top=max(top,c.nv)
    return top,cs
def run(sample,tol,limit,save):
    rs=[r for r in front() if r[-1]==4];rs=rs[::max(1,len(rs)//sample)][:sample] if sample else rs
    start=cost();keys={(w,m) for j,h,n,g in rs for _,_,cc in ts(1,h,tol) for w,m,p,mp in cc}
    global PROJ
    PROJ=input_tables(keys);res=[]
    for j,h,n,g in rs:
        nv,cs=geom(h,tol)
        with Solver(name='cadical195',bootstrap_with=cs) as s:
            s.conf_budget(limit);a=s.solve_limited();con=s.accum_stats()['conflicts']
            if a:
                model={v+64 for v in s.get_model() if 1<=v<=512}|{v+1 for v in range(64) if h>>v&1}
                es=elist(1,model);axes,fc=audit_edges(es);assert len(es)==683 and fc[4]==0
                (HERE/'683.json').write_text(json.dumps(es));raise RuntimeError('physical witness')
        res.append([j,hex(h),n,nv,len(cs),a,con]);print(res[-1],round(cost()-start,3),flush=True)
    commit(f'cuts4-{sample}-{tol}-{limit}',dict(keys=len(keys),rows=res),start,save)
    print(meter(start),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--sample',type=int,default=4);p.add_argument('--tol',type=int,default=4);p.add_argument('--limit',type=int,default=10000);p.add_argument('--record',action='store_true');a=p.parse_args();run(a.sample,a.tol,a.limit,a.record)
