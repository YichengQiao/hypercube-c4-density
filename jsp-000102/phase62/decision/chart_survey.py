"""Join the published 68 A-profile charts and the complete strengthened physical formula."""
import argparse
from collections import Counter
from functools import lru_cache
import gzip,hashlib,json,os,platform,runpy,sys,time
from itertools import combinations
from pathlib import Path
from threading import Timer

P=Path(__file__).resolve().parent
J=P.parents[1]
HBASE="ecbeb0211d8b04ef770885dd832bc74c6c45c8b23a975bba771c2c88403ce9f4"
HALL="7b1b113e8a402a5d538a5041ed5e1aaa3d941cccecef3132eb33e0551ad6e9e0"
sha=lambda b:hashlib.sha256(b).hexdigest()

def peak_kib():
    if os.name!='nt':
        import resource
        return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(1024 if sys.platform=='darwin' else 1)
    import ctypes as c
    from ctypes import wintypes as w
    class Mem(c.Structure):
        _fields_=[('cb',w.DWORD),('faults',w.DWORD)]+[(k,c.c_size_t) for k in
           ('peak','working','pp','p','pn','n','pf','pfpeak')]
    m=Mem();m.cb=c.sizeof(m)
    h=c.windll.kernel32.GetCurrentProcess;h.restype=w.HANDLE
    query=c.windll.psapi.GetProcessMemoryInfo;query.argtypes=[w.HANDLE,c.POINTER(Mem),w.DWORD]
    assert query(h(),c.byref(m),m.cb)
    return m.peak//1024

def parse(raw):
    rows=[tuple(map(int,line.split())) for line in raw.splitlines()]
    assert all(r and r[-1]==0 and all(r[:-1]) for r in rows)
    return [r[:-1] for r in rows]

class Inputs:
    def __init__(self,upstream):
        source=upstream/'phase59'/'global-cases'
        sys.path.insert(0,str(source))
        self.parent=runpy.run_path(str(source/'model.py'))
        self.parent['controls']()
        self.prior=json.loads((source/'probes.json').read_bytes())['rows']
        self.catalog=json.loads((source/'branches.json').read_bytes())
        self.dependencies={f.relative_to(upstream).as_posix():sha(f.read_bytes()) for f in
                           [source/'model.py',source/'charts.py',source/'probes.json',source/'branches.json',
                            upstream/'phase56'/'decision-a'/'model.py']}
        self.es=list((v,w) for v,w in combinations(range(256),2) if (v^w).bit_count()==1)
        assert self.es==self.parent['base']['cube'](8)[0]
        parent_top,parent_rows,_=self.parent['shared']()
        self.base=self.parent['base']['body'](parent_rows)
        assert parent_top==3056 and len(parent_rows)==17664
        assert sha(self.parent['serialize'](parent_top,parent_rows))==HBASE
        full=gzip.decompress((P/'type-a.cnf.gz').read_bytes())
        assert sha(full)==HALL
        header,raw=full.split(b'\n',1)
        assert header==b'p cnf 6382 36477' and raw.startswith(self.base)
        self.tail=parse(raw[len(self.base):])
        assert len(self.tail)==18813
        used={abs(l) for r in self.tail for l in r}
        assert used-set(range(1,1025))==set(range(3057,6383))
        assert used&set(range(1,1025))==set(range(1,1025))
        assert [(r['group'],r['index']) for r in self.prior]==[
            (g,i) for g,n in [('seven_faces',65),('regular',3)] for i in range(n)]

    @lru_cache(maxsize=2)
    def extra(self,p):
        def lift(l):
            return l if abs(l)<=3056 else (1 if l>0 else -1)*(abs(l)+p-3056)
        rows=[tuple(lift(x) for x in row) for row in self.tail]
        used={abs(l) for row in rows for l in row}
        assert used==set(range(1,1025))|set(range(p+1,p+3327))
        return rows,self.parent['base']['body'](rows)

    def one(self,r):
        p,rows=self.parent['model'](r['group'],r['index'])
        prefix=self.parent['serialize'](p,rows)
        assert sha(prefix)==r['cnf_sha256'] and (p,len(rows))==(r['variables'],r['clauses'])
        assert r['mask']==self.catalog[r['group']][r['index']]['mask']
        _,prefix=prefix.split(b'\n',1)
        assert prefix.startswith(self.base)
        extra,suffix=self.extra(p)
        top=p+3326;count=len(rows)+len(extra)
        raw=f'p cnf {top} {count}\n'.encode('ascii')+prefix+suffix
        return raw,rows+extra,dict(group=r['group'],index=r['index'],mask=r['mask'],
                                  parent_sha256=r['cnf_sha256'],variables=top,clauses=count,sha256=sha(raw))

def verify_sat(es,physical,group,mask):
    G={e for j,e in enumerate(es,1) if j in physical}
    assert [sum((v^w)==1<<i for v,w in G) for i in range(8)]==[88]+[85]*7
    assert all(not {(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)}<=G for x in range(256)
               for a,b in combinations([1<<i for i in range(8) if not x&(1<<i)],2))
    for k,(i,j) in enumerate(combinations(range(1,8),2)):
        t=(mask>>k)&1
        for a in (0,1):
            for b in (0,1):
                count=sum((x>>i&1)==a==(y>>i&1) and (x>>j&1)==b==(y>>j&1) for x,y in G)
                if group=='regular':assert (count>=129)==((a,b)==(t,1-t))
                elif t and (a,b)==(0,0):assert count>=129
    return sorted(G)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--upstream',type=Path,default=J,help='jsp-000102 directory containing the published phase56/59 sources')
    ap.add_argument('--survey',action='store_true',help='run one 100-conflict / 0.20-second probe per chart')
    ap.add_argument('--record',action='store_true',help='write the survey receipt')
    ap.add_argument('--emit',type=Path);ap.add_argument('--group',choices=['seven_faces','regular']);ap.add_argument('--index',type=int)
    args=ap.parse_args()
    if args.record and not args.survey:ap.error('--record requires --survey')
    if len({bool(args.emit),args.group is not None,args.index is not None})!=1:ap.error('--emit, --group and --index are used together')
    if args.emit and args.survey:ap.error('choose formula emission or the complete survey')
    t=time.process_time();wall=time.monotonic();source=Inputs(args.upstream.resolve())
    receipt=P/'charts.json';old=None if args.record or args.emit else json.loads(receipt.read_bytes())
    if old:assert old['input_sha256']==source.dependencies
    if args.survey:
        try:from pysat.solvers import Glucose4
        except ImportError:
            sys.path.insert(0,str(J.parent/'proof'/'.deps'));from pysat.solvers import Glucose4
        import pysat
    output=[];forms=[];results=Counter();lab_verified=0
    for i,r in enumerate(source.prior):
        if args.emit and (r['group'],r['index'])!=(args.group,args.index):continue
        each=time.process_time();ew=time.monotonic()
        raw,rows,facts=source.one(r);forms.append(facts)
        if args.emit:
            args.emit.write_bytes(gzip.compress(raw,mtime=0) if args.emit.suffix=='.gz' else raw);print(facts);return
        if old:assert old['rows'][i]['formula']==facts
        report={}
        if args.survey:
            with Glucose4(bootstrap_with=rows) as s:
                s.conf_budget(100);timer=Timer(.2,s.interrupt);timer.daemon=True
                timer.start();search=time.process_time();sw=time.monotonic()
                try:v=s.solve_limited(expect_interrupt=True)
                finally:timer.cancel();timer.join()
                status={None:'UNKNOWN',True:'SAT-witness',False:'UNSAT-unverified'}[v]
                report=dict(status=status,search_cpu=round(time.process_time()-search,5),
                            search_wall=round(time.monotonic()-sw,5),stats=s.accum_stats())
                if v:
                    report['edges']=verify_sat(source.es,set(s.get_model()),r['group'],r['mask'])
                    lab_verified+=1
                results[status]+=1
            report.update(row_cpu=round(time.process_time()-each,5),row_wall=round(time.monotonic()-ew,5))
        output.append(dict(formula=facts,**report))
    if args.emit:raise ValueError('chart index outside the catalogue')
    order_sha=sha(json.dumps(forms,sort_keys=True,separators=(',',':')).encode())
    if old:assert old['ordered_formula_table_sha256']==order_sha
    cost=dict(cpu=round(time.process_time()-t,4),elapsed=round(time.monotonic()-wall,4),peak_KiB=peak_kib())
    if args.record:
        receipt.write_text(json.dumps(dict(rows=output,input_sha256=source.dependencies,enhanced_sha256=HALL,
                           ordered_formula_table_sha256=order_sha,solver='Glucose4',pysat=pysat.__version__,
                           system=platform.system(),conflicts_requested=100,search_timeout=.2,statuses=results,
                           checked_witnesses=lab_verified,verified_unsat=0,cost=cost),indent=1)+'\n')
    print(len(forms),order_sha,results,cost)
if __name__=='__main__':main()
