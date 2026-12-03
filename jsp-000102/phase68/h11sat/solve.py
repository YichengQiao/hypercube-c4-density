"""Two unrestricted Q6 layers over a fixed eleven-hole vertical column in Q7."""
import argparse,gzip,hashlib,itertools,json,resource,subprocess,tempfile,time
from pathlib import Path
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver

D=Path(__file__).resolve().parent
J=D.parents[1]
AXES=tuple(1<<d for d in range(6))
E=[(x,x+b) for b in AXES for x in range(64) if not x&b]
IX={e:i+1 for i,e in enumerate(E)}
def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+c.ru_stime+c.ru_utime
def sha(b):return hashlib.sha256(b).hexdigest()
def dimacs(n,cs):
    return (f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in cs)).encode()
def inputs():
    rows=json.loads((D.parent/'joint/physical.json').read_bytes())
    assert len(rows)==len({(int(r['holes']),tuple(r['degrees'])) for r in rows})==83
    assert len({int(r['holes']) for r in rows})==55
    return rows
def formula(mask,counts,strength=0):
    assert 0<=mask<1<<64 and len(counts)==6
    n=384;cs=[];byedge={}
    for e,(x,y) in enumerate(E,1):
        a,b=e,192+e
        if ((mask>>x)|(mask>>y))&1:
            byedge[e]=[-a,-b]
        else:
            n+=1;z=n
            cs.extend(([-a,-b],[a,b,z],[-a,-z],[-b,-z]))
            byedge[e]=[z]
    def atmost(ls,k):
        nonlocal n
        if k<0:cs.append([]);return
        if k>=len(ls):return
        c=CardEnc.atmost(ls,k,top_id=n,encoding=EncType.seqcounter);n=max(n,c.nv);cs.extend(c.clauses)
    def atleast(ls,k):atmost([-x for x in ls],len(ls)-k)
    for a,b in itertools.combinations(AXES,2):
        for x in range(64):
            if x&(a|b):continue
            face=[IX[e] for e in [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)]]
            for off in (0,192):cs.append([-(i+off) for i in face])
    # Lower bounds per direction suffice: trimming within each direction attains exact counts.
    for i,target in enumerate(counts):
        losses=[lit for e in range(32*i+1,32*i+33) for lit in byedge[e]]
        atmost(losses,len(losses)-target)
    if strength:
        caps=[list(map(int,ln.split())) for ln in (J/'phase63/transfer/caps.txt').read_text().splitlines()]
        for d in (3,4):
            for axes in itertools.combinations(range(6),d):
                active=sum(1<<j for j in axes);items=[]
                for base in range(64):
                    if base&active:continue
                    vertices=[base+sum((1<<axes[j]) for j in range(d) if s>>j&1) for s in range(1<<d)]
                    m=sum(1<<t for t,v in enumerate(vertices) if mask>>v&1)
                    es=[IX[(v,v+(1<<a))] for v in vertices for a in axes if not v&(1<<a)]
                    losses=[lit for e in es for lit in byedge[e]]
                    cap=caps[d-1][m];items.append((losses,len(losses)-cap,cap))
                delta=sum(c for _,_,c in items)-sum(counts[a] for a in axes)
                if delta<0:cs.append([]);continue
                if delta>strength:continue
                for ls,lb,_ in items:
                    if lb>0:atleast(ls,lb)
                    atmost(ls,lb+delta)
    return n,cs

def witness(mask,pair,counts):
    g=set()
    for l,w in enumerate(pair):
        g.update((x+64*l,y+64*l) for i,(x,y) in enumerate(E) if w>>i&1)
    g.update((x,x+64) for x in range(64) if not mask>>x&1)
    obs=[sum((x^y)==1<<i for x,y in g) for i in range(7)];assert obs==[*counts,64-mask.bit_count()]
    hist=[0]*5
    for a,b in itertools.combinations([1<<i for i in range(7)],2):
        for x in range(128):
            if x&(a|b):continue
            hist[sum(e in g for e in [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)])]+=1
    assert sum(hist)==672 and hist[-1]==0
    return hist

def run(args):
    st=cpu();ref=inputs();ii=list(range(len(ref)))
    if args.prior:ii=[r[0] for r in json.loads((D/(args.prior+'.json')).read_bytes())['checked']['rows'] if r[5] is None]
    ii=ii[args.lo:args.hi];rows=[];attempt=[]
    receipt=D/(args.name+'.json')
    before={} if args.record else {r[0]:r for r in json.loads(receipt.read_bytes())['checked']['rows']}
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);checker=wd/'check'
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',checker],check=True,capture_output=True)
        def vfy(*extra):
            p=subprocess.run([checker,'formula','proof','-C',*extra],cwd=wd,capture_output=True)
            assert p.returncode==0 and b's VERIFIED' in p.stdout,p.stdout[-200:]
        for j in ii:
            r=ref[j];h=int(r['holes']);counts=r['degrees'];assert h.bit_count()==11 and sum(counts)==246
            nv,cs=formula(h,counts,args.strength);b=dimacs(nv,cs);(wd/'formula').write_bytes(b)
            name=f'{args.name}-{j:02}.gz';pf=D/name;res=None
            if args.record:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as solver:
                    solver.conf_budget(args.limit);ans=solver.solve_limited();attempt.append([j,ans,solver.accum_stats()['conflicts']])
                    if ans is True:
                        sel={v for v in solver.get_model() if v>0};words=[0,0]
                        for i,need in enumerate(counts):
                            avail=[(o,k) for o in range(2) for k in range(32*i,32*i+32) if 1+k+192*o in sel];assert len(avail)>=need
                            for o,k in avail[:need]:words[o]|=1<<k
                        hist=witness(h,words,counts);res=['SAT',list(map(hex,words)),hist]
                    elif ans is False:
                        (wd/'proof').write_text('\n'.join(solver.get_proof())+'\n');trim=wd/'trim';trim.unlink(missing_ok=True);vfy('-l','trim')
                        pf.write_bytes(gzip.compress(trim.read_bytes() if trim.exists() else b'0\n',mtime=0))
                        res=['UNSAT',name]
            else:res=before[j][5]
            if res and res[0]=='SAT':
                assert witness(h,[int(x,16) for x in res[1]],counts)==res[2]
            if res and res[0]=='UNSAT':
                z=pf.read_bytes();(wd/'proof').write_bytes(gzip.decompress(z));vfy();res=['UNSAT',name,sha(z),len(z)]
            rows.append([j,h,counts,nv,len(cs),res,sha(b)])
            if len(rows)%20==0:print('processed',len(rows),round(cpu()-st,2),flush=True)
    ck=dict(strength=args.strength,requested=args.limit,rows=rows)
    if args.record:receipt.write_text(json.dumps(dict(checked=ck,attempts=attempt,cpu_s=round(cpu()-st,4)),separators=(',',':'))+'\n')
    else:assert json.loads(receipt.read_bytes())['checked']==ck
    print(len(rows),'SAT',sum(bool(r[5]) and r[5][0]=='SAT' for r in rows),'UNSAT',sum(bool(r[5]) and r[5][0]=='UNSAT' for r in rows),'cpu',round(cpu()-st,4),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('name');p.add_argument('--lo',type=int,default=0);p.add_argument('--hi',type=int)
    p.add_argument('--prior');p.add_argument('--strength',type=int,default=0);p.add_argument('--limit',type=int,default=3000);p.add_argument('--record',action='store_true')
    run(p.parse_args())
