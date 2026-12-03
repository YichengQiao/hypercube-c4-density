from project import *
from terminal import encode
from hashlib import sha256
def read(name):return json.loads(gzip.decompress((D/name).read_bytes()))
def instances():
    for ds,pairs in read('front.json.gz')['checked']['terms']:
        for h,w in pairs:yield h,ds
def sha(raw):return sha256(raw).hexdigest()
def run(record):
    start=cpu()
    file=D/'proofs.json.gz';records=[]
    if record:from pysat.solvers import Solver
    else:old=read(file.name)
    with tempfile.TemporaryDirectory()as t:
        root=Path(t)
        src=J.parent/'proof/q6_recheck/drat-trim.c'
        subprocess.run(['gcc','-O2',src,'-o',root/'c'],capture_output=True,check=True)
        for j,(h,p)in enumerate(instances()):
            n,C=encode(h,p)
            raw=(f'p cnf {n} {len(C)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in C)).encode()
            if record:
                with Solver(name='cadical195',bootstrap_with=C,with_proof=True)as s:
                    s.conf_budget(50000);assert s.solve_limited() is False
                    conflicts=s.accum_stats()['conflicts']
                    proof='\n'.join(s.get_proof())+'\n'
            else:conflicts,proof=old[j]['conflicts'],old[j]['drat']
            row=dict(id=j,h=hex(h),q=p,variables=n,clauses=len(C),sha256=sha(raw),conflicts=conflicts,drat=proof)
            if not record:assert row==old[j]
            records.append(row)
            (root/'f').write_bytes(raw);(root/'p').write_bytes(proof.encode())
            chk=subprocess.run([root/'c','f','p','-C'],cwd=root,check=True,capture_output=True)
            assert b's VERIFIED' in chk.stdout
    assert len(records)==266
    if record:file.write_bytes(gzip.compress(json.dumps(records,separators=(',',':')).encode(),mtime=0))
    else:assert old==records
    ck=dict(file=sha(file.read_bytes()),size=file.stat().st_size,conflicts=sum(r['conflicts']for r in records),verified=len(records))
    result=dict(checked=ck,cpu_s=round(cpu()-start,3))
    out=D/'proofs.json'
    if record:out.write_text(json.dumps(result,indent=1)+'\n')
    else:assert json.loads(out.read_bytes())['checked']==ck
    print(result)
if __name__=='__main__':run('--record'in sys.argv)
