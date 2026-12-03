"""Exact CNF projection of the 20 conditional-price tests on an arbitrary 14-hole mask."""
from tables import *
from functools import lru_cache
import argparse,hashlib,time

def neg(l):return not l if type(l) is bool else -l

@lru_cache(maxsize=None)
def borders(pattern):
    top=[];bottom=[]
    for h,value in enumerate(pattern):
        if value:
            if all(not pattern[h|(1<<i)] for i in range(8) if not h>>i&1):top.append(h)
        elif all(pattern[h&~(1<<i)] for i in range(8) if h>>i&1):bottom.append(h)
    return top,bottom

class Model:
    def __init__(self,chart,cross=85):
        self.n=64;self.cl=[];self.gates=[];self.chart=chart;self.cross=cross
        x=list(range(1,65));self.clause([self.threshold(x,14)]);self.clause([neg(self.threshold(x,15))])
        for req,cells in chart:
            loss=[];budget=sum(max(values) for mask,bits,values in cells)-(req-85+cross)
            for mask,bits,values in cells:
                mx=max(values);lits=[v+1 for v in bits]
                for j in range(1,mx-min(values)+1):
                    pattern=tuple(mx-v>=j for v in values)
                    u=self.new(('table',lits,pattern));top,bottom=borders(pattern)
                    for t in top:self.clause([u]+[lits[i] for i in range(8) if not t>>i&1])
                    for t in bottom:self.clause([-u]+[-lits[i] for i in range(8) if t>>i&1])
                    loss.append(u)
            self.clause([neg(self.threshold(loss,budget+1))])
    def new(self,gate):
        self.n+=1;self.gates.append(gate);return self.n
    def clause(self,row):
        seen=set();lits=[]
        for x in row:
            if x is True:return
            if x is False or x in seen:continue
            if -x in seen:return
            seen.add(x);lits.append(x)
        self.cl.append(lits)
    def either(self,old,x,lower):
        if old is True:return True
        if lower is False:return old
        if lower is True and old is False:return x
        u=self.new(('total',old,x,lower))
        for row in ([neg(old),u],[neg(x),neg(lower),u],[-u,old,x],[-u,old,lower]):self.clause(row)
        return u
    def threshold(self,lits,k):
        if k<=0:return True
        if k>len(lits):return False
        last=[True]+[False]*k
        for j,v in enumerate(lits):
            for t in range(min(k,j+1),0,-1):last[t]=self.either(last[t],v,last[t-1])
        return last[k]
    def extend(self,h):
        values=[False]+[bool(h>>i&1) for i in range(64)]
        def bit(l):
            if type(l) is bool:return l
            return values[l] if l>0 else not values[-l]
        for form in self.gates:
            if form[0]=='table':
                _,xs,p=form;v=p[sum(bit(l)<<i for i,l in enumerate(xs))]
            else:
                _,a,b,c=form;v=bit(a) or (bit(b) and bit(c))
            values.append(v)
        assert len(values)==self.n+1
        return all(any(bit(l) for l in row) for row in self.cl)
    def dimacs(self):
        return (f'p cnf {self.n} {len(self.cl)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in self.cl)).encode()

def fresh(f,timeout):
    import threading
    try:from pysat.solvers import Glucose4
    except ImportError:
        if sys.platform!='win32':raise SystemExit('--solve and --record require python-sat on the Python search path')
        sys.path.insert(0,str(P.parents[2]/'proof/.deps'))
        from pysat.solvers import Glucose4
    with Glucose4(bootstrap_with=f.cl) as solver:
        timer=threading.Timer(timeout,solver.interrupt);tm=time.monotonic();cpu=time.process_time();timer.start()
        try:ans=solver.solve_limited(expect_interrupt=True)
        finally:timer.cancel()
        out=dict(status={True:'SAT',None:'UNKNOWN',False:'UNSAT-unverified'}[ans],cpu_seconds=round(time.process_time()-cpu,3),
                 wall_seconds=round(time.monotonic()-tm,3),counts=solver.accum_stats())
        if ans is True:
            h=sum(1<<(v-1) for v in solver.get_model() if 0<v<=64);assert f.extend(h) and h.bit_count()==14 and min(raw_scores(f.chart,h))>=f.cross-85
            out['holes']=hex(h);out['scores']=raw_scores(f.chart,h)
        return out

def run(o):
    if not 0<=o.root<20:raise ValueError('root must be 0..19')
    charts=tables()
    if o.cnf:
        Path(o.cnf).write_bytes(Model(charts[o.root],o.cross).dimacs());return
    if o.solve:
        print(json.dumps(fresh(Model(charts[o.root],o.cross),o.seconds)));return
    cpu=time.process_time();wall=time.monotonic()
    import resource
    witnesses=json.loads((P/'real.json').read_bytes())['checked']['rows'];results=[];pilots={}
    for j,(chart,r) in enumerate(zip(charts,witnesses)):
        f=Model(chart);h=int(r['holes'],16);raw=f.dimacs()
        assert f.extend(h) and h.bit_count()==14 and min(raw_scores(chart,h))>=0
        assert not f.extend(h&(h-1)) and not f.extend(h|(1<<next(v for v in range(64) if not h>>v&1)))
        bad=(1<<14)-1;assert min(raw_scores(chart,bad))<0 and not f.extend(bad)
        results.append(dict(root=j,variables=f.n,clauses=len(f.cl),sha256=hashlib.sha256(raw).hexdigest(),
                            holes=hex(h),scores=raw_scores(chart,h),negative_14_holes=hex(bad)))
        if o.record and j in (0,5):pilots[j]=fresh(f,o.seconds)
    dest=P/'cnf.json'
    if o.record:dest.write_text(json.dumps(dict(checked=results,bounded_fresh=pilots,cost=dict(cpu_seconds=round(time.process_time()-cpu,3),
                       wall_seconds=round(time.monotonic()-wall,3),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==results
    print('20 SAT 64-hole projections checked',pilots)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--root',type=int,default=0);p.add_argument('--cross',type=int,default=85)
    p.add_argument('--cnf');p.add_argument('--solve',action='store_true');p.add_argument('--seconds',type=float,default=2.5)
    p.add_argument('--record',action='store_true');run(p.parse_args())
