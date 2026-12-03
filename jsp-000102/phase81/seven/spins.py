"""Independent spin-CNF formulas for the final 16 roles. Default is read-only."""
import argparse,gzip,hashlib,json,subprocess,sys,tempfile,time
from pathlib import Path
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'phase57/spins'))
import physical
def sha(b):return hashlib.sha256(b).hexdigest()
def flat(scratch,record):
    F=P.parent/'flat'
    blocks=json.loads((F/'field.json').read_bytes())['rows']
    cases=[[b['start']+i,m] for b in blocks for i,*ms in b['tail'] for m in ms]
    f=P/'flat-words.json'
    if scratch:
        rows=set()
        for name,(n,h,_) in json.loads((F/'geo.json').read_bytes())['data'].items():
            if not name.startswith('w'):continue
            raw=(scratch/name).read_bytes()
            assert sha(raw)==h and raw.count(b'\n')==n
            rows.update(raw.splitlines())
        rows=sorted(rows)
        assert len(rows)==sum(b['words'] for b in blocks)
        for b in blocks:
            assert sha(b'\n'.join(rows[b['start']:b['start']+b['words']])+b'\n')==b['hashes'][0]
        data={str(i):rows[i].decode('ascii') for i,m in cases}
        if record:f.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
        assert data==json.loads(f.read_bytes())
    rows={int(i):v for i,v in json.loads(f.read_bytes()).items()}
    assert sorted(rows)==sorted(set(i for i,m in cases))
    return rows,cases
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--discover',action='store_true')
    ap.add_argument('--record',action='store_true')
    ap.add_argument('--flat',action='store_true')
    ap.add_argument('--scratch',type=Path,help='Reconstruct the zero-vertical rows from flat/geo.py output')
    a=ap.parse_args()
    if not __debug__:raise RuntimeError('Assertions required')
    st=time.process_time(); wall=time.monotonic()
    prefix='flat-' if a.flat else ''
    if a.flat:rows,cases=flat(a.scratch,a.record)
    else:
        rows=gzip.decompress((P/'words.gz').read_bytes()).splitlines()
        cases=json.loads((P/'tail.json').read_bytes())['checked']
    physical.readrow=lambda i:list(map(int,rows[i].split()))
    pf=P/(prefix+'proofs.json.gz')
    with tempfile.TemporaryDirectory() as tmp:
        T=Path(tmp); src=P.parents[2]/'proof/q6_recheck/drat-trim.c'
        if a.discover:
            from pysat.solvers import Glucose4
            data=[]
        else:
            import resource
            data=json.loads(gzip.decompress(pf.read_bytes()))['records']
            assert len(data)==len(cases)
            subprocess.run(['gcc','-std=gnu99','-O2',str(src),'-o',str(T/'drat')],check=True)
        checked=[]
        for j,(i,m) in enumerate(cases):
            c,meta=physical.make(i,m,roots_mode='empties')
            cnf=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,cl))+' 0\n' for cl in c.cl)).encode()
            if a.discover:
                with Glucose4(bootstrap_with=c.cl,with_proof=True) as solver:
                    solver.conf_budget(1000)
                    assert solver.solve_limited() is False
                    pr=solver.get_proof()
                    if not pr or pr[-1]!='0':pr.append('0')
                    data.append(dict(index=i,mask=m,drat='\n'.join(pr)+'\n',
                        cnf=sha(cnf),conflicts=solver.accum_stats()['conflicts']))
            else:
                rec=data[j]
                assert [rec['index'],rec['mask'],rec['cnf']]==[i,m,sha(cnf)]
                drat=rec['drat'].encode('ascii')
                (T/'graph.cnf').write_bytes(cnf)
                (T/'proof.drat').write_bytes(drat)
                r=subprocess.run([str(T/'drat'),str(T/'graph.cnf'),str(T/'proof.drat')],check=True,capture_output=True)
                assert b's VERIFIED' in r.stdout
                checked.append(dict(index=i,role=m,variables=c.n,clauses=len(c.cl),cnf=sha(cnf),drat=sha(drat)))
    cpu=time.process_time()-st
    if a.discover:
        pf.write_bytes(gzip.compress(json.dumps(dict(records=data,cpu=cpu)).encode(),mtime=0))
        print(len(data),'discovered',cpu)
    else:
        r=resource.getrusage(resource.RUSAGE_CHILDREN)
        out=dict(checked=checked,checker=sha(src.read_bytes()),cpu=cpu+r.ru_utime+r.ru_stime,wall=time.monotonic()-wall)
        q=P/(prefix+'spins.json')
        if a.record:q.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
        else:assert checked==json.loads(q.read_bytes())['checked']
        print(len(checked),'VERIFIED',out['cpu'])
if __name__=='__main__':main()
