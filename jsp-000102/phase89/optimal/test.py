from boards import *
import gzip,json,resource,subprocess,tempfile,sys,time
from threading import Timer
def cpu():
    t=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+t.ru_utime+t.ru_stime
def work(p,seconds=0):
    tic=cpu();cs=model(p);raw=dimacs(cs)
    print(p,raw.split(b'\n',1)[0],flush=True)
    facts=dict(p=p,sha=digest(raw),bytes=len(raw),clauses=len(cs))
    f=HERE/f'p{p}.json';pf=HERE/f'p{p}.drat.gz'
    if seconds:
        from pysat.solvers import Glucose4
        with Glucose4(bootstrap_with=cs,with_proof=True) as s:
            timer=Timer(seconds,s.interrupt);timer.start()
            try:ans=s.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join()
            d=dict(status={True:'SAT',False:'UNSAT',None:'UNKNOWN'}[ans],conflicts=s.accum_stats()['conflicts'])
            print(d,cpu()-tic,flush=True)
            if ans is False:
                proof=('\n'.join(s.get_proof())+'\n').encode()
                pf.write_bytes(gzip.compress(proof,compresslevel=5,mtime=0))
            elif ans:
                y=set(s.get_model());d['graph']=[i for i in range(1024)if deletion(i)not in y and (source(i)in y or addition(i)in y)]
            if ans is not False:
                print(d,flush=True)
                return
        d.update(facts,proof_sha=digest(proof),proof_bytes=pf.stat().st_size,make_cpu_s=cpu()-tic)
    else:
        d=json.loads(f.read_text());assert all(d[key]==v for key,v in facts.items())
        proof=gzip.decompress(pf.read_bytes());assert digest(proof)==d['proof_sha']
    a=cpu()
    with tempfile.TemporaryDirectory()as td:
        tmp=Path(td);exe=tmp/'drat'
        subprocess.run(['gcc','-O2','-std=gnu99',JSP.parent/'proof/q6_recheck/drat-trim.c','-o',exe],check=True)
        (tmp/'cnf').write_bytes(raw);(tmp/'proof').write_bytes(proof)
        v=subprocess.check_output([exe,tmp/'cnf',tmp/'proof'])
        assert b's VERIFIED' in v
    d['check_cpu_s']=cpu()-a
    if seconds:f.write_text(json.dumps(d,indent=2)+'\n')
    print(p,'verified',d['check_cpu_s'],flush=True)
if __name__=='__main__':
    if not __debug__:raise ValueError()
    if len(sys.argv)>1:
        work(sys.argv[1],float(sys.argv[2])if len(sys.argv)>2 else 0)
    else:
        for p in ['20010','21010','22200','12000','12100',
                  '210003','211003','220003','221003']:work(p)

