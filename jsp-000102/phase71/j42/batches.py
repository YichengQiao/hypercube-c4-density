"""Enumerate projections on the two B sheets and refute their complement."""
from pathlib import Path
import argparse,gzip,hashlib,json,sys,tempfile,subprocess,time
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path.insert(0,str(D.parent/'four'))
from barm import cases,model,blockB,explore,cpu
from pysat.solvers import Solver

def sha(s):
    return hashlib.sha256(s).hexdigest()

def instance(h,q,words):
    n,cs=model(h,q)
    cs.extend(blockB(int(w,16)) for w in words)
    raw=(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,c))+' 0\n'for c in cs)).encode()
    with Solver(name='glucose4',bootstrap_with=cs,with_proof=True)as s:
        s.conf_budget(200000)
        assert s.solve_limited() is False
        proof=('\n'.join(s.get_proof())+'\n').encode()
    return raw,proof

def certify(h,q,words,d):
    raw,proof=instance(h,q,words)
    (d/'f').write_bytes(raw)
    (d/'p').write_bytes(proof)
    check=subprocess.run([d/'checker','f','p','-C'],cwd=d,capture_output=True,check=True)
    assert b's VERIFIED' in check.stdout
    return [sha(raw),sha(proof),len(proof)]

def run(start,stop,record):
    t0=cpu()
    group=cases(42)
    assert len(group)==1404
    with tempfile.TemporaryDirectory()as td:
        w=Path(td)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',w/'checker'],capture_output=True,check=True)
        for batch in range(start,stop):
            path=D/f'b{batch}.json.gz'
            old=None if record else json.loads(gzip.decompress(path.read_bytes()))['checked']
            start=cpu()
            rows=[]
            for i,idx,h,q in group[batch::12]:
                words=explore(h,q)if record else old[len(rows)][1]
                assert len(words)==len(set(words))
                cert=certify(h,q,words,w)
                rows.append([i,words,cert])
            used=round(cpu()-start,3)
            if record:
                path.write_bytes(gzip.compress(json.dumps(dict(checked=rows,cpu_s=used),separators=(',',':')).encode(),mtime=0))
            else:
                assert old==rows
            print(batch,len(rows),sum(len(r[1])for r in rows),used,round(cpu()-t0,3),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int,default=12)
    p.add_argument('--record',action='store_true')
    a=p.parse_args()
    run(a.start,a.stop,a.record)
