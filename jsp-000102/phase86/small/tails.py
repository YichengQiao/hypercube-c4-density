"""Check independent DRAT refutations of roles left by finite propagation."""
import gzip,hashlib,inspect,json,subprocess,sys,tempfile,time
from pathlib import Path
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'phase57/spins'))
import physical
def sha(raw):return hashlib.sha256(raw).hexdigest()
def file(name):return json.loads(gzip.decompress((P/(name+'.gz')).read_bytes()))
def cases():
    for line in file('weak')['checked'][-1].splitlines():
        i,n,*w=map(int,line.split())
        assert len(w)==17+n
        for m in w[17:]:yield 'weak',i,m,w[:17]
def main(t):
    st=time.process_time()
    discover='--discover' in sys.argv
    prefix='f'+sys.argv[sys.argv.index('--flat')+1]+'-' if '--flat'in sys.argv else ''
    if discover:
        from pysat.solvers import Glucose4
    else:
        import resource
        src=P.parents[2]/'proof/q6_recheck/drat-trim.c'
        subprocess.run(['gcc','-std=gnu99','-O2',src,'-o',t/'check'],check=True)
        old=file(prefix+'proofs')['checked']
    records=[]
    for g,i,m,w in cases():
        physical.readrow=lambda k:w
        fn=physical.make
        for rad in (0,1):
            if not discover and rad!=old[len(records)]['rad']:continue
            c,meta=fn(i,m,radius=rad)
            b=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,z))+' 0\n'for z in c.cl)).encode()
            h=dict(group=g,idx=i,role=m,rad=rad,cnf=sha(b))
            if discover:
                with Glucose4(bootstrap_with=c.cl,with_proof=True)as sol:
                    sol.conf_budget(6000)
                    ok=sol.solve_limited()
                    if ok is not False:continue
                    p=sol.get_proof()
                    if not p or p[-1]!='0':p.append('0')
                    h.update(drat='\n'.join(p)+'\n',conflicts=sol.accum_stats()['conflicts'])
            else:
                q=old[len(records)];assert all(q[k]==v for k,v in h.items())
                p=q['drat'].encode('ascii')
                (t/'cnf').write_bytes(b); (t/'drat').write_bytes(p)
                r=subprocess.run([t/'check',t/'cnf',t/'drat'],capture_output=True,check=True)
                assert b's VERIFIED'in r.stdout
                h.update(drat=sha(p))
            records.append(h);break
        else:raise ValueError((g,i,m))
    cpu=time.process_time()-st
    if not discover:
        assert len(old)==len(records)
        cpu+=sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2])
    key=prefix+('proofs' if discover else 'verified')
    if discover or '--record' in sys.argv:
        (P/(key+'.gz')).write_bytes(gzip.compress(json.dumps(dict(checked=records,cpu=cpu)).encode(),mtime=0))
    else:assert records==file(key)['checked']
    print(len(records),key,cpu)
if __name__=='__main__':
    if not __debug__:raise ValueError('no -O')
    with tempfile.TemporaryDirectory()as d:main(Path(d))
