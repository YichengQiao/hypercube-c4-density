"""Independent SAT portfolio on the last exceptional mask of chart zero."""
from pathlib import Path
import argparse,gzip,hashlib,json,resource,subprocess,sys,tempfile,time
D=Path(__file__).resolve().parent
A=D.parent/'affine'
sys.path.insert(0,str(A))
from strongcnf import stronger_formula,stronger_tables
from extension import dimacs,elist,audit_edges
from pysat.solvers import Solver

def formulate(level):
    lines=gzip.decompress((A/'tail0-5.gz').read_bytes()).splitlines()
    assert len(lines)==1
    idx,mask,count,group=lines[0].split()
    row=(mask.decode(),int(count),int(group),'0x0','0x0')
    tables,words=stronger_tables(0,[row],level)
    nv,clauses=stronger_formula(0,row,tables,words,level)
    return int(idx),int(mask,16),clauses,dimacs(nv,clauses)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--discover',action='store_true')
    a=p.parse_args()
    st=time.process_time();runs=[]
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);ck=tmp/'check'
        subprocess.run(['gcc','-O2',str(D.parents[2]/'proof/q6_recheck/drat-trim.c'),'-o',str(ck)],check=True,capture_output=True)
        for level,name,budget in [(24,'cadical195',26000),(24,'maplechrono',12000),(25,'cadical195',26000)]:
            idx,mask,cs,raw=formulate(level);f=tmp/'input';f.write_bytes(raw)
            cert=D/f'root0-{name}-{level}.drat.gz'
            row=dict(index=idx,mask=hex(mask),level=level,solver=name,conf_budget=budget,formula_sha256=hashlib.sha256(raw).hexdigest())
            if a.discover:
                with Solver(name=name,bootstrap_with=cs,with_proof=True) as sol:
                    sol.conf_budget(budget);out=sol.solve_limited()
                    row.update(status='SAT' if out else 'UNSAT' if out is False else 'UNKNOWN',conflicts=sol.accum_stats()['conflicts'])
                    if out:
                        phy={x+64 for x in sol.get_model() if 1<=x<=512}|{k+1 for k in range(64) if mask>>k&1}
                        es=elist(0,phy);axes,fc=audit_edges(es);assert len(es)==683 and fc[4]==0
                        (D/'witness683.json').write_text(json.dumps(es));raise SystemExit('Found physical witness')
                    if out is False:
                        proof=tmp/'proof';proof.write_text('\n'.join(sol.get_proof())+'\n')
                        small=tmp/'trim'
                        q=subprocess.run([ck,f,proof,'-C','-l',small],capture_output=True)
                        assert q.returncode==0 and b's VERIFIED' in q.stdout,q.stdout[-500:]
                        cert.write_bytes(gzip.compress(small.read_bytes() if small.exists() else b'0\n',mtime=0))
            if cert.exists():
                rawproof=cert.read_bytes();proof=tmp/'proof';proof.write_bytes(gzip.decompress(rawproof))
                q=subprocess.run([ck,f,proof,'-C'],capture_output=True)
                assert q.returncode==0 and b's VERIFIED' in q.stdout
                row.update(status='UNSAT independently checked',proof_sha256=hashlib.sha256(rawproof).hexdigest(),bytes=len(rawproof))
            runs.append(row);print(row,flush=True)
            if cert.exists():break
    if a.discover:
        usage=resource.getrusage(resource.RUSAGE_CHILDREN)
        (D/'runs.json').write_text(json.dumps(dict(runs=runs,cpu_s=round(time.process_time()-st+usage.ru_utime+usage.ru_stime,3),
           peak_kib=max(usage.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),indent=1)+'\n')
    else:
        old=json.loads((D/'runs.json').read_bytes())['runs']
        for r,o in zip(runs,old,strict=True):
            assert all(o[k]==v for k,v in r.items())
if __name__=='__main__':main()
