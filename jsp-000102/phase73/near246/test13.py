"""Bounded physical decisions for the disjunction of all quotas of each hole word."""
from group13 import *
sys.path.insert(0,str(J/'phase71/column'))
from multiple import formula
from pysat.solvers import Solver
import itertools
def checker(p):
    src=J.parent/'proof/q6_recheck/drat-trim.c'
    (p/'c.c').write_text(src.read_text().replace('#define BIGINIT     1000000','#define BIGINIT     16000'))
    subprocess.run(['gcc','-O2',p/'c.c','-o',p/'c'],check=True,capture_output=True)
def wire(n,c):
    return (f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,cl))+' 0\n'for cl in c)).encode()
def verify(p,b,r):
    (p/'f').write_bytes(b);(p/'d').write_bytes(r)
    step=subprocess.run([p/'c','f','d','-C'],cwd=p,check=True,capture_output=True)
    assert b's VERIFIED'in step.stdout
bonds=[(x+s,x+s+2**i) for x in range(64)for i in range(6)if not(x>>i&1)for s in [0,64]]
cols=[sum(2**k for k,(x,y)in enumerate(bonds)if y-x==2**i)for i in range(6)]
def positive(w,h,q):
    low=[(w&b).bit_count()for b in cols]
    assert any(all(a<=b for a,b in zip(v,low))for v in q)
    edges={e for i,e in enumerate(bonds)if w>>i&1}
    edges.update((x,x+64)for x in range(64)if not h>>x&1)
    for i,j in itertools.combinations([2**i for i in range(7)],2):
        for x in range(128):
            if x&(i|j):continue
            assert not {(x,x+i),(x,x+j),(x+i,x+i+j),(x+j,x+i+j)}<=edges
def run(o):
    t=cpu();cases=groups()
    if o.minimum:
        cases=[(h,[z for z in q if min(z)==o.minimum])for h,q in cases]
    ids=[i for i,(_,q) in enumerate(cases)if q];record=[]
    if o.prior:
        old={}
        for path in o.prior:old.update((r[0],r)for r in read(path+'.json.gz')['records'])
        ids=[i for i in ids if i not in old or old[i][1]=='?']
    ids=ids[::o.stride][:o.count]
    fn=D/(o.name+'.json.gz')
    if not o.record:
        s=read(fn.name);ids=[r[0] for r in s['records']];o.conf=s['conf']
    with tempfile.TemporaryDirectory()as d:
        p=Path(d);checker(p)
        for i in ids:
            if o.record and cpu()-t>o.budget:break
            h,q=cases[i]
            n,c,v=formula(h,q,246)
            for x in range(64):
                if not(h>>x&1):continue
                clause=[]
                for j,(a,b) in enumerate(bonds):
                    if j%2 or x not in (a,b) or (h>>(x^a^b)&1):continue
                    n+=1;clause.append(n);c.extend([[-n,j+1],[-n,j+2]])
                c.append(clause)
            b=wire(n,c)
            with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
                s.conf_budget(o.conf);state=s.solve_limited();cf=s.accum_stats()['conflicts']
                if state is True:
                    w=sum(2**(k-1)for k in s.get_model()if 1<=k<=384)
                    positive(w,h,q);row=[i,'+',digest(b),cf,hex(w)]
                elif state is False:
                    r=('\n'.join(s.get_proof())+'\n').encode()
                    verify(p,b,r);row=[i,'-',digest(b),cf,digest(r),len(r)]
                else:row=[i,'?',digest(b),cf]
            record.append(row)
            if len(record)%250==0:print(len(record),Counter(r[1]for r in record),cpu()-t,flush=True)
    ck=dict(records=record,conf=o.conf)
    if o.record:fn.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
    else:assert ck==read(fn.name)
    print(o.name,len(record),Counter(r[1]for r in record),cpu()-t,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('name')
    p.add_argument('--record',action='store_true');p.add_argument('--prior',nargs='+')
    p.add_argument('--minimum',type=int)
    p.add_argument('--budget',type=float,default=50)
    p.add_argument('--conf',type=int,default=2500);p.add_argument('--stride',type=int,default=1)
    p.add_argument('--count',type=int)
    run(p.parse_args())
