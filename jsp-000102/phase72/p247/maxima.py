"""Block downsets of real maximal fillings of a prescribed 247 quota chart."""
import argparse,gzip,json,hashlib,sys,time,subprocess,resource,tempfile,collections
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
sys.path.insert(0,str(J/'phase68/next12'))
from labelled import encode
def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+c.ru_utime+c.ru_stime
read=lambda p:json.loads(gzip.decompress(p.read_bytes()))
def inputs():
    return [(i,int(c['holes'],16),c['q'])for i,c in enumerate(read(J/'phase70/balanced.json.gz')['checked']['charts'])if c['sat']]
def wire(n,c):
    return (f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in c)).encode()
bonds=[(x+s,x+s+2**i) for x in range(64)for i in range(6)if not(x>>i&1)for s in [0,64]]
cols=[sum(2**k for k,(x,y)in enumerate(bonds)if y-x==2**i)for i in range(6)]
def run(o):
    start=cpu()
    if o.record:from pysat.solvers import Solver
    with tempfile.TemporaryDirectory()as t:
        t=Path(t)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',t/'cc'],check=True,capture_output=True)
        for idx,h,q in inputs():
            if o.ids and idx not in o.ids:continue
            n,c=encode(h,q);geo=[sum(2**(-x-1)for x in cl) for cl in c if all(-384<=y<0 for y in cl)]
            block=lambda w:[k+1 for k in range(384)if not(w>>k&1)]
            path=D/f'chart-{idx}.json.gz'
            if o.record:
                words=[]
                with Solver(name='cadical195',bootstrap_with=c)as so:
                    while True:
                        if cpu()-start>o.cpu:print('budget',idx,len(words));return
                        if not so.solve():break
                        v=sum(2**(k-1)for k in so.get_model()if 0<k<=384)
                        while True:
                            t0=v
                            for g in geo:
                                r=g & ~v
                                if not(r & (r-1)):t0|=r
                            free=t0^((1<<384)-1)
                            if not free:break
                            v|=free & -free
                        so.add_clause(block(v));words.append(hex(v))
            else:lock=read(path);words=lock['checked']['words']
            for v in words:
                w=int(v,16);assert all((w&b).bit_count()>=q[i]for i,b in enumerate(cols))
                assert all(w&g!=g for g in geo)
                c.append(block(w))
            doc=wire(n,c)
            if o.record:
                with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
                    s.conf_budget(50000)
                    if s.solve_limited()is not False:print('incomplete',idx);continue
                    pf='\n'.join(s.get_proof())+'\n'
            else:pf=lock['checked']['proof']
            (t/'d').write_bytes(doc);(t/'p').write_text(pf)
            a=subprocess.run([t/'cc','d','p','-C'],capture_output=True,cwd=t,check=True)
            assert b's VERIFIED' in a.stdout
            data=dict(h=hex(h),q=q,sha=hashlib.sha256(doc).hexdigest(),words=words,proof=pf)
            sec=round(cpu()-start,3)
            if o.record:path.write_bytes(gzip.compress(json.dumps(dict(checked=data,cumulative_s=sec)).encode(),mtime=0))
            else:assert data==lock['checked']
            print(idx,collections.Counter(int(w,16).bit_count()for w in words),sec,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('ids',type=int,nargs='*');p.add_argument('--record',action='store_true')
    p.add_argument('--cpu',type=int,default=15)
    run(p.parse_args())
