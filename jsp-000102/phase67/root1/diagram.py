"""SAT on all legal physical extensions with an optimal-word diagram for every saturated cell."""
from common import *
from pysat.card import CardEnc,EncType,ITotalizer
from pysat.solvers import Solver
from extension import dimacs
from functools import cache
def tabulate(keys):
    sortedkeys=sorted(keys)
    data='\n'.join(f'{w} {m} {caps[w][m]} 1' for w,m in sortedkeys)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'w'
        src=HERE.parents[1]/'phase64/censuscheck/conditional.cpp'
        sp.run(['g++','-std=c++20','-O3','-march=native',src,'-o',exe],check=True)
        raw=sp.check_output([exe],input=(str(len(sortedkeys))+'\n'+data+'\n').encode())
    out={}
    for ln in raw.splitlines():
        w,m,*vs=map(int,ln.split());out[w,m]=vs
    assert sorted(out)==sortedkeys
    return out

@cache
def diagram(w,m):
    words=TABLE[w,m]
    codes=[];ref={};common1=(1<<40)-1;ones=0
    for x in words:common1&=x;ones|=x
    fs=[(j,bool(common1>>j&1)) for j in range(40) if not(ones^common1)>>j&1]
    rest=[j for j in range(40) if (ones^common1)>>j&1]
    def rec(group,bits):
        if not bits:return 0
        # Near-balanced projections keep the family tree small. Intern equal subfamilies.
        j=bits[0];other=bits[1:];low=[x for x in group if not x>>j&1];high=[x for x in group if x>>j&1]
        a=rec(low,other) if low else -1;b=rec(high,other) if high else -1
        if a==b:return a
        key=(j,a,b)
        if key not in ref:
            codes.append(key);ref[key]=len(codes)
        return ref[key]
    top=rec(words,rest)
    return fs,codes,top

def formula(h,tol,compact=True):
    clauses=[];top=512
    sq=red.primary.square_clauses(roots[1],h)
    for row in sq:clauses.append([-(i+1) for i in range(512) if row>>i&1])
    for k,goal in enumerate((43,43,43,39,39,39,85)):
        z=CardEnc.equals(list(range(1+64*k,1+64*k+(128 if k==6 else 64))),goal,top_id=top,encoding=EncType.totalizer)
        clauses.extend(z.clauses);top=max(top,z.nv)
    for goal,slack,areas in ts(1,h,tol):
        defs=[]
        for w,m,p,mp in areas:
            top+=1;defect=top;defs.append(defect);fs,nodes,head=diagram(w,m)
            for j,pos in fs:clauses.append([defect,(1+mp[j])*(1 if pos else -1)])
            # A rejected row of a reduced decision diagram must keep a defect.
            base=top
            for i,(j,a,b) in enumerate(nodes,1):
                for v,lit in ((a,mp[j]+1),(b,-mp[j]-1)):
                    if v!=0:clauses.append([-base-i,lit]+([] if v<0 else [base+v]))
            top+=len(nodes)
            if head>0:clauses.append([defect,base+head])
        if slack<8:
            z=CardEnc.atmost(defs,slack,top_id=top,encoding=EncType.seqcounter)
            top=max(top,z.nv);clauses.extend(z.clauses)
    return top,clauses
TABLE={}
def run(slack,tol,limit,sample,save):
    global TABLE
    start=cost();rows=[r for r in front() if r[-1]==slack]
    if sample:rows=rows[::max(1,len(rows)//sample)][:sample]
    keys={(w,m) for j,h,n,g in rows for _,_,cs in ts(1,h,tol) for w,m,p,mp in cs}
    TABLE=tabulate(keys);counts=[];seen=0
    for j,h,n,g in rows:
        nv,cs=formula(h,tol)
        with Solver(name='cadical195',bootstrap_with=cs,with_proof=False) as s:
            s.conf_budget(limit);ans=s.solve_limited();conf=s.accum_stats()['conflicts']
            if ans:
                from extension import elist,audit_edges
                sol={v+64 for v in s.get_model() if 1<=v<=512}|{v+1 for v in range(64) if h>>v&1}
                es=elist(1,sol);axes,fc=audit_edges(es);assert len(es)==683 and fc[4]==0
                (HERE/'683.json').write_text(json.dumps(es));raise RuntimeError('683 physical witness found')
        counts.append([j,hex(h),n,ans,conf]);seen+=ans is False
    print('rows',len(rows),'closed',seen,counts[:12],meter(start),flush=True)
    commit(f'bdd-{slack}-{tol}-{limit}-{sample}',counts,start,save)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--slack',type=int,default=0);p.add_argument('--tol',type=int,default=1);p.add_argument('--limit',type=int,default=5000);p.add_argument('--sample',type=int,default=8);p.add_argument('--record',action='store_true');a=p.parse_args();run(a.slack,a.tol,a.limit,a.sample,a.record)
