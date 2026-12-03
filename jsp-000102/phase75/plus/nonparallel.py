"""Four folded degree patterns of the unique nonparallel repair. Variables 1..128 encode axial joins."""
from pathlib import Path
from itertools import combinations,product
import sys,hashlib,gzip,json,time
D=Path(__file__).resolve().parent
def clauses(twist):
    # Horizontal slot plus optional fold.
    def h(s,v,i,k=0):
        m=(1<<i)-1
        return 129+448*(2*k+s)+64*i+((v&m)|((v>>1)&~m))
    def parity(a,b):
        for r in range(1<<len(a)):
            if (r.bit_count()%2)!=b:yield [-p if r>>i&1 else p for i,p in enumerate(a)]
    def degree(a,l,u):
        for x in combinations(a,9-l):yield list(x)
        for x in combinations(a,1+u):yield [-v for v in x]
    t={0,2,4,5};u={1,6}
    for x in sorted(t):yield [1+x]
    for x in sorted(u):yield [-1-x]
    for s in (0,1):
        yield [h(s,0,1)]; yield [h(s,4,0)]
    for x,a in ((0,0),(4,1)):
        yield [-h(0,x,a)]
        for d in range(7):
            if d==a:continue
            if d<3:
                yield [h(0,x,d)]; yield [h(0,x^(1<<a),d)]
            else:
                yield from parity([h(0,x,d),h(0,x^(1<<a),d)],1)
    for s in (0,1):
        for x in range(128):
            for k in range(2):
                z=[h(s,x,d,k)for d in range(7)]+[1+x]
                l=5;u=6
                if x in (0,4): 
                    if k:l=u=4+((twist>>(x//4)&1)^s)
                    else:l=u=5+s
                if x in (2,5):l=u=6-k
                if x in (1,6) and not s and not k:l=u=4
                yield from degree(z,l,u)
            for d in range(7):
                if x>>d&1:continue
                y=x^(1<<d)
                yield from parity([h(s,x,d),h(s,x,d,1),1+x,1+y],1)
                if not s and (x,d)not in ((0,1),(4,0)):
                    for p in (-1,1):yield [-1-x,-1-y,p*h(0,x,d),p*h(1,x,d)]
                for b in range(d):
                    if x>>b&1:continue
                    for k in range(2):
                        yield from parity([h(s,x,d,k),h(s,x,b,k),h(s,y,b,k),h(s,x^(1<<b),d,k)],1)
def solve(t,conf):
    sys.path.insert(0,str(D.parents[2]/'proof/.deps'))
    from pysat.solvers import Glucose4
    now=time.process_time();c=list(clauses(t))
    with Glucose4(bootstrap_with=c,with_proof=True)as s:
        s.conf_budget(conf);res=s.solve_limited();stat=s.accum_stats()
        if res==False:
            p=('\n'.join(s.get_proof())+'\n').encode();(D/f'p{t}.gz').write_bytes(gzip.compress(p,mtime=0))
        meta=dict(t=t,conf_budget=conf,result=res,stats=stat,cpu_s=time.process_time()-now)
        print(meta,flush=True)
        return meta
if __name__=='__main__':
    d=[solve(k,int(sys.argv[1]))for k in range(4)]
    (D/'pilot.json').write_text(json.dumps(d,indent=2)+'\n')



