"""Reconstruct the 355 full physical CNFs and check every DRAT with the C checker."""
import argparse,collections,gzip,hashlib,json,resource,subprocess,sys,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path.insert(0,str(D.parent/'h11sat'));from solve import formula,dimacs,cpu
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    st=cpu();t=time.monotonic();data=json.loads((D/'245.json').read_bytes())['checked'];rows=data['rows']
    assert data['orbits']==len(rows)==355 and data['records']==sum(r['mul'] for r in rows)==3182
    lens=[];proofbytes=0;counter=hashlib.sha256()
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);exe=wd/'check'
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',exe],check=True,capture_output=True)
        for row in rows:
            m=int(row['holes'],16);e=row['degrees'];assert m.bit_count()==11 and sum(e)==245
            assert row['result'] is False
            n,cs=formula(m,e);cnf=dimacs(n,cs);assert hashlib.sha256(cnf).hexdigest()==row['cnf']
            f=D/'245-proofs'/row['proof'];z=f.read_bytes();proof=gzip.decompress(z);counter.update(z);proofbytes+=len(z)
            (wd/'physical.cnf').write_bytes(cnf);(wd/'proof').write_bytes(proof)
            v=subprocess.run([exe,'physical.cnf','proof','-C'],cwd=wd,capture_output=True)
            assert v.returncode==0 and b's VERIFIED' in v.stdout,(row,v.stdout[-200:])
            lens.append([n,len(cs)])
    res=dict(verified=len(rows),min_vars=min(x for x,y in lens),max_vars=max(x for x,y in lens),
        min_clauses=min(y for x,y in lens),max_clauses=max(y for x,y in lens),
        proof_bytes=proofbytes,proofs_sha256=counter.hexdigest())
    path=D/'replay.json'
    if args.record:path.write_text(json.dumps(dict(checked=res,cpu_s=cpu()-st,wall_s=time.monotonic()-t,
        peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),indent=1)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==res
    print(res,'CPU',round(cpu()-st,3),flush=True)
if __name__=='__main__':main()
