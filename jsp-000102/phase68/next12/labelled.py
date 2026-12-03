"""Independent edge-major CNF, all 38 physical inputs, no geometric reduction."""
import argparse, gzip, hashlib, itertools, json, resource, subprocess, tarfile, tempfile, time
from pathlib import Path
P=Path(__file__).resolve().parent; J=P.parents[1]

def encode(H,targets):
    ids={}; clauses=[]; losses=[[] for _ in range(6)];nv=0
    for x in range(64):
        for i in range(6):
            y=x^(1<<i)
            if x>y: continue
            for z in (0,1):
                nv+=1;ids[x+64*z,y+64*z]=nv
    assert nv==384
    for (x,y),low in list(ids.items()):
        if x>=64:continue
        hi=ids[x+64,y+64]; s=losses[(x^y).bit_length()-1]
        if ((H>>x|H>>y)&1):s.extend([-low,-hi])
        else:
            # A slot with two present heavy edges permits at most one of its horizontal copies.
            clauses.append([-low,-hi]);nv+=1
            clauses.append([low,hi,nv]);s.append(nv)
    for i,j in itertools.combinations(range(6),2):
        for x in range(128):
            a=x^(1<<i);b=x^(1<<j)
            if min(a,b)<x:continue
            c=a^(1<<j)
            clauses.append([-ids[e] for e in ((x,a),(x,b),(a,c),(b,c))])
    def atmost(ls,cap):
        # Forward-only unary threshold tree. Setting every threshold to its actual
        # truth value extends every allowed assignment; exceeding the cap forces
        # the forbidden root threshold in every extension.
        nonlocal nv
        if cap<0:clauses.append([]);return
        if cap>=len(ls):return
        def tree(seq):
            nonlocal nv
            if len(seq)==1:return seq
            k=len(seq)//2;a,b=tree(seq[:k]),tree(seq[k:])
            c=list(range(nv+1,nv+1+min(cap+1,len(seq))));nv+=len(c)
            for i in range(len(a)+1):
                for j in range(len(b)+1):
                    if not 1<=i+j<=len(c):continue
                    clauses.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[c[i+j-1]])
            return c
        clauses.append([-tree(ls)[cap]])
    for ls,t in zip(losses,targets):atmost(ls,len(ls)-t)
    return nv,clauses

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');op=ap.parse_args()
    if op.record:from pysat.solvers import Solver
    def cpu():
        r=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+r.ru_utime+r.ru_stime
    t=time.monotonic();c=cpu();rows=json.loads(gzip.decompress((P/'full.json.gz').read_bytes()))['checked']['rows']
    assert len(rows)==38
    proofs=[] if op.record else [bytes.fromhex(s) for s in json.loads(gzip.decompress((P/'labelled-drats.json.gz').read_bytes()))]
    rec=[]
    with tempfile.TemporaryDirectory() as td:
        wd=Path(td);checker=wd/'checker';subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',checker],check=True,capture_output=True)
        for i,(_,hh,*target) in enumerate(rows):
            H=int(hh);nv,cs=encode(H,target)
            raw=('p cnf %d %d\n'%(nv,len(cs))+''.join(' '.join(map(str,r))+' 0\n' for r in cs)).encode()
            if op.record:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as sol:
                    sol.conf_budget(10000);status=sol.solve_limited()
                    assert status is False,(i,status)
                    proofs.append(('\n'.join(sol.get_proof())+'\n').encode())
            b=proofs[i];(wd/'f').write_bytes(raw);(wd/'p').write_bytes(b)
            o=subprocess.run([checker,'f','p','-C'],cwd=wd,capture_output=True);assert o.returncode==0 and b's VERIFIED' in o.stdout
            rec.append(dict(id=i,H=hex(H),directions=target,cnf_sha=hashlib.sha256(raw).hexdigest(),drat_sha=hashlib.sha256(b).hexdigest(),variables=nv,clauses=len(cs)))
    use=dict(cpu_seconds=round(cpu()-c,3),wall_seconds=round(time.monotonic()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if op.record:
        (P/'labelled-drats.json.gz').write_bytes(gzip.compress(json.dumps([b.hex() for b in proofs],separators=(',',':')).encode(),mtime=0))
        (P/'labelled.json').write_text(json.dumps(dict(checked=rec,usage=use),indent=1)+'\n')
    else:assert rec==json.loads((P/'labelled.json').read_bytes())['checked']
    print('independent physical CNF proofs verified:',len(rec),'compressed bytes',(P/'labelled-drats.json.gz').stat().st_size,use)
if __name__=='__main__':main()

