"""Bound all six perpendicular pairs of Q5 prisms in the surviving eleven-hole records."""
import argparse,collections,gzip,hashlib,json,sys,time
from functools import cache
from pathlib import Path
from refine import images
from slots import formula,check,dimacs
from pysat.solvers import Solver
D=Path(__file__).resolve().parent
J=D.parents[1]
F=D/'prism-proofs'
def compress(mask,sites):
    return sum(((mask>>x)&1)<<i for i,x in enumerate(sites))
def sections(n):
    return [[tuple(x for x in range(1<<n) if x>>d&1==s) for s in (0,1)] for d in range(n)]

def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    t=time.process_time();q=json.loads((D.parent/'joint/physical.json').read_bytes())
    tab=list(map(int,(J/'phase63/transfer/caps.txt').read_text().splitlines()[-1].split()))
    sec=sections(5);slice6=sections(6);F.mkdir(exist_ok=True)
    @cache
    def canon(m):return min(images(m)) if m else 0
    @cache
    def bound(m):
        k=m.bit_count()
        return min(112,80+5*k,100+k,sum(tab[compress(m,s)] for pair in sec for s in pair)//4)
    upper={};lower={};log={};pending=set()
    def solve(m,target):
        if target>upper.get(m,bound(m)):return False
        if lower.get(m,0)>=target:return True
        key=f'{m:08x}-{target}'
        if key in pending:return None
        n,cs,es=formula(m,target)
        with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as solver:
            solver.conf_budget(9000);ok=solver.solve_limited()
            rec=dict(status=ok,sha=hashlib.sha256(dimacs(n,cs)).hexdigest(),conflicts=solver.accum_stats()['conflicts'])
            if ok is False:
                pf='\n'.join(solver.get_proof()).encode()+b'\n';path=F/(key+'.drat.gz')
                if args.record:path.write_bytes(gzip.compress(pf,mtime=0))
                assert gzip.decompress(path.read_bytes())==pf
                upper[m]=target-1
            elif ok is True:
                Y=set(solver.get_model());boards=[sum(1<<i for i in range(80) if i+l*80+1 in Y) for l in range(2)]
                check(boards,m,target);lower[m]=sum(z.bit_count() for z in boards);rec['boards']=list(map(hex,boards))
            else:pending.add(key)
            log[key]=rec
            return ok
    allpairs=[]
    for row in q:
        H=int(row['holes']);e=row['degrees']
        allpairs.append([(sum(e)-e[i],canon(compress(H,a)),canon(compress(H,b))) for i,(a,b) in enumerate(slice6)])
    for passes in range(2):
        for rr in allpairs:
            if any(upper.get(a,bound(a))+upper.get(b,bound(b))<u for u,a,b in rr):continue
            for u,a,b in sorted(rr,key=lambda row:sum(upper.get(z,bound(z)) for z in row[1:])-row[0]):
                for m,other in ((a,b),(b,a)):
                    v=u-upper.get(other,bound(other))
                    if not passes and bound(m)-v>1:continue
                    solve(m,v)
                    if upper.get(m,bound(m))+upper.get(other,bound(other))<u:break
                if upper.get(a,bound(a))+upper.get(b,bound(b))<u:break
    result=[]
    for rr in allpairs:
        cert=next(([i,u,hex(a),upper.get(a,bound(a)),hex(b),upper.get(b,bound(b))] for i,(u,a,b) in enumerate(rr)
                if upper.get(a,bound(a))+upper.get(b,bound(b))<u),None)
        result.append(cert)
    data=dict(source_sha=hashlib.sha256((D.parent/'joint/physical.json').read_bytes()).hexdigest(),attempts=log,rows=result)
    path=D/'prisms.json'
    if args.record:path.write_text(json.dumps(dict(checked=data,cpu_s=time.process_time()-t),indent=1)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==data
    print('closed',sum(x is not None for x in result),'of',len(result),'queries',collections.Counter(v['status'] for v in log.values()),'cpu',time.process_time()-t,flush=True)
if __name__=='__main__':main()
