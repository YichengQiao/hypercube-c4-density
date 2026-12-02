"""Emit the deterministic row-401 mother CNF, discover a DRAT, or cold-check DRAT/LRAT."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tempfile,time
from pathlib import Path
import physical

HERE=Path(__file__).resolve().parent
def sha(data):return hashlib.sha256(data).hexdigest()
def archive(raw,path):path.write_bytes(gzip.compress(raw,compresslevel=9,mtime=0))
def dimacs():
    c,geom=physical.make(401,None,spins=False,roots_mode='endpoints')
    raw=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,cl))+' 0\n' for cl in c.cl)).encode()
    return c,geom,raw

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--discover',action='store_true');p.add_argument('--make-lrat',action='store_true')
    p.add_argument('--emit-cnf',type=Path);p.add_argument('--emit-lrat',type=Path)
    p.add_argument('--checker',type=Path);a=p.parse_args();start=time.process_time();wall=time.monotonic()
    c,meta,raw=dimacs()
    if a.emit_cnf:a.emit_cnf.write_bytes(raw)
    dp=HERE/'401.drat.gz';lp=HERE/'401.lrat.gz';receipt=HERE/'proof.json'
    if a.discover:
        from pysat.solvers import Glucose4
        with Glucose4(bootstrap_with=c.cl,with_proof=True) as s:
            s.conf_budget(20000);r=s.solve_limited();assert r is False
            lines=s.get_proof();proof=('\n'.join(lines)+'\n').encode();conf=s.accum_stats()['conflicts']
        assert proof.rstrip().splitlines()[-1]==b'0'
        archive(proof,dp);archive(raw,HERE/'401.cnf.gz')
        j={'row_index':401,'physical_support':physical.readrow(401),'physical_meta':meta,
           'clauses':len(c.cl),'variables':c.n,'cnf_bytes':len(raw),'cnf_sha256':sha(raw),
           'drat_bytes':len(proof),'drat_sha256':sha(proof),'requested_conflicts':20000,
           'actual_conflicts':conf,'discovery_cpu_s':time.process_time()-start,
           'discovery_wall_s':time.monotonic()-wall}
        receipt.write_text(json.dumps(j,indent=1)+'\n')
        print(j,flush=True);return
    j=json.loads(receipt.read_bytes())
    drat=gzip.decompress(dp.read_bytes())
    assert raw==gzip.decompress((HERE/'401.cnf.gz').read_bytes()) and sha(raw)==j['cnf_sha256'] and sha(drat)==j['drat_sha256']
    if a.emit_lrat:
        lrat=gzip.decompress(lp.read_bytes());assert sha(lrat)==j['lrat_sha256'];a.emit_lrat.write_bytes(lrat)
    if (a.emit_cnf or a.emit_lrat) and not a.make_lrat:return
    with tempfile.TemporaryDirectory(prefix='cube57-drat-') as temp:
        t=Path(temp);(t/'in.cnf').write_bytes(raw);(t/'trace').write_bytes(drat)
        checked=a.checker
        if checked is None:
            gcc=shutil.which('gcc')
            if not gcc:raise SystemExit('Use Linux/WSL with GCC, or supply --checker /path/to/drat-trim.')
            checked=t/'drat-trim'
            subprocess.run([gcc,'-O2','-std=gnu99',str(physical.PROJECT/'proof/q6_recheck/drat-trim.c'),'-o',str(checked)],check=True,capture_output=True)
        log=subprocess.check_output([str(checked.resolve()),str(t/'in.cnf'),str(t/'trace'),'-L',str(t/'trace.lrat'),'-c',str(t/'core.cnf')])
        assert b's VERIFIED' in log,log
        lrat=(t/'trace.lrat').read_bytes();core=(t/'core.cnf').read_bytes()
        if a.make_lrat:
            archive(lrat,lp);archive(core,HERE/'401-core.cnf.gz')
            j.update(lrat_sha256=sha(lrat),lrat_bytes=len(lrat),core_sha256=sha(core),core_bytes=len(core),
                     core_header=core.splitlines()[0].decode(),last_drat_log=log.decode(errors='replace').splitlines()[-10:])
            receipt.write_text(json.dumps(j,indent=1)+'\n')
        assert sha(lrat)==j['lrat_sha256'] and sha(core)==j['core_sha256']
        print('VERIFIED',j['cnf_sha256'],'LRAT',sha(lrat),len(lrat),'core',core.splitlines()[0],'wall',time.monotonic()-wall)

if __name__=='__main__':main()
