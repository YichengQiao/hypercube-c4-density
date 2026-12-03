"""Regenerate signed physical decisions with deterministic CaDiCaL and verify every DRAT."""
from final import *
from trits import setup,deny_trit,formula,verify,wire,checker,Solver
def batch():
    selected={}
    for name in ['full','tail']:
        raw=read(name+'.json.gz')
        selected[name]=[(r[0],None,[],r[2],r[4],r[5],raw['conf'])for r in raw['records']if r[1]=='-']
    for name in ['tri','tri4']+list(special):
        out=[]
        for r in read(name+'.json.gz'):
            if not r['complete']:continue
            i,d=r['id']if type(r['id'])==list else (r['id'],None)
            out.append((i,d,r['words'],r['sha'],r['trace'],r['bytes'],500000))
        selected[name]=out
    return selected
def main(o):
    t=cpu();clock=time.monotonic()
    lock=D/'sources.json'
    for f,h in json.loads(lock.read_bytes()).items():assert digest((D/f).read_bytes())==h,f
    steps=['summary.py','final.py'] if o.quick else ['scan246.py','groups.py','summary.py','final.py']
    for f in steps:subprocess.run([sys.executable,'-B',D/f],check=True)
    gs=groups();counts={};totbytes=0
    with tempfile.TemporaryDirectory()as tmp:
        p=Path(tmp)
        if o.stock:
            subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',p/'c'],check=True,capture_output=True)
        else:checker(p)
        for label,task in batch().items():
            if o.quick:task=[sorted(task,key=lambda r:r[-2])[len(task)//2]]
            for i,d,ww,sh,pr,length,conf in task:
                h,q=gs[i];q=q if d is None else [q[d]]
                if label in ('full','tail'):n,c,_=formula(h,q,246)
                else:
                    n,c,high=setup(h,q)
                    c.extend(deny_trit(high,ternary(int(w,16)))for w in ww)
                raw=wire(n,c);assert digest(raw)==sh,(label,i,d)
                with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
                    s.conf_budget(conf);assert s.solve_limited()is False,(label,i,d)
                    pf=('\n'.join(s.get_proof())+'\n').encode()
                assert digest(pf)==pr and len(pf)==length,(label,i,d)
                verify(p,raw,pf);totbytes+=length
                if o.export:
                    o.export.mkdir(exist_ok=True)
                    key=f'{label}-{i}'+(''if d is None else f'-{d}')
                    for ts,b in [('cnf',raw),('drat',pf)]:
                        (o.export/(key+'.'+ts+'.gz')).write_bytes(gzip.compress(b,mtime=0))
            counts[label]=len(task)
            print(label,len(task),cpu()-t,flush=True)
    if not o.quick:assert sum(counts.values())==3594 and totbytes==978106262
    data=dict(source=digest(lock.read_bytes()),quick=o.quick,stock=o.stock,proofs=counts,total_bytes=totbytes,
        cpu_s=cpu()-t,wall_s=time.monotonic()-clock,
        peak_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
    print(data)
    if o.receipt:o.receipt.write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--quick',action='store_true');p.add_argument('--stock',action='store_true')
    p.add_argument('--receipt',type=Path);p.add_argument('--export',type=Path)
    main(p.parse_args())
