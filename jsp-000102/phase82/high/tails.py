"""Check independent DRAT refutations of roles left by finite propagation."""
import gzip,hashlib,inspect,json,subprocess,sys,tempfile,time
from pathlib import Path
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'phase57/spins'))
import physical
def sha(raw):return hashlib.sha256(raw).hexdigest()
def file(name):return json.loads(gzip.decompress((P/(name+'.gz')).read_bytes()))
def alt():
    s=inspect.getsource(physical.make)
    assert s.count('-(3*target-2048)')==2
    s=s.replace('-(3*target-2048)','-(3*target-2047)')
    s=s.replace('for v in sorted(roots):','''excepts=[[],[]]; active={x for e in T for x in ep(e)}
    for v in sorted(roots):
        if v not in active:
            ex=C.var();excepts[v.bit_count()%2].append(ex)
            cost=[C.AND([-ex,l]) for l in C.charge([get(e) for e in star(v)])]
            QU+=cost;QG+=cost;continue
''').replace('deleted=[]','for L in excepts:C.cap(L,1)\n    deleted=[]')
    ns=dict(vars(physical))
    exec(s,ns)
    return ns['make']
def cases():
    if '--flat' in sys.argv:
        group=int(sys.argv[sys.argv.index('--flat')+1])
        keep=file(f'rich{group}')['checked'][-1][-1]
        rows=file('flat')['checked']['words']
        for off in range(group,min(group+500,800),100):
            for i,*ms in file(f'field-{off}')['checked']['tail']:
                if i in keep:
                    for m in ms:yield 'flat',i,m,rows[i]
        return
    w=file('words')['checked']['words']
    for a in ['30','28','26']:
        for i in range(0,len(w[a]),40):
            q=file(f'd-{a}-{i}')['checked']
            assert q['words']==len(w[a][i:i+40])
            for index,*ms in q['tail']:
                for m in ms:yield a,index,m,w[a][index]
    q=file('close')['checked']
    for i,*ms in q['tail']:
        for m in ms:yield 'close',i,m,q['words'][i]
    q=file('dist')['checked']
    for i,n,*row in q['tail']:
        assert q['words'][i]==row[:16] and len(row)==16+n
        for m in row[16:]:yield 'dist',i,m,q['words'][i]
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
        fn=alt()if g=='dist'else physical.make
        for rad in (0,1):
            if not discover and rad!=old[len(records)]['rad']:continue
            c,meta=fn(i,m,radius=rad)
            b=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,z))+' 0\n'for z in c.cl)).encode()
            h=dict(group=g,idx=i,role=m,rad=rad,cnf=sha(b))
            if discover:
                with Glucose4(bootstrap_with=c.cl,with_proof=True)as sol:
                    sol.conf_budget(3000)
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

