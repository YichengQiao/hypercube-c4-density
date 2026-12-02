"""Offline verifier for the 27 replacement refutations. Run inside the extracted archive."""
from collections import Counter
from pathlib import Path
import gzip,hashlib,json,resource,subprocess,sys,tempfile,time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
import physical
from standard import faces, physical_clauses, ep, gate_model, budget
from canonical_key import key

def sha(b):return hashlib.sha256(b).hexdigest()

def check():
    st=time.monotonic(); d=json.loads((HERE/'manifest.json').read_bytes())
    for name,h in d['source_hashes'].items():
        assert sha((HERE/name).read_bytes())==h
    g=gzip.decompress((HERE/'source/remaining.txt.gz').read_bytes());assert sha(g)==d['ledger_sha256']
    rows=[list(map(int,l.split())) for l in g.splitlines()];assert len(rows)==3521
    physical.readrow=lambda i:rows[i]
    parent=json.loads((HERE/'source/phase57-manifest.json').read_bytes())
    latest=json.loads((HERE/'source/phase58-manifest.json').read_bytes())
    old=json.loads((HERE/'source/prior-cover.json').read_bytes())
    admitted={i for i,r in enumerate(rows) if sum(sum(e%8==a for e in r)%2 for a in range(8)) in (1,7)}
    cover={r['row'] for r in old['rows']}
    earlier={r['row'] for r in parent['cases'] if r['status']=='UNSAT'}
    newer={r['row'] for r in latest['cases'] if r['status']=='UNSAT'}
    blocks=[cover,{401},earlier,newer]
    assert list(map(len,blocks))==[27,1,183,349] and sum(map(len,blocks))==len(set.union(*blocks))==560
    assert set.union(*blocks)==admitted
    assert d['scope']==sorted(cover)
    assert [r['row'] for r in d['cases']]+d['unprocessed']==sorted(cover)
    signatures=set()
    for idx in sorted(admitted):
        k,_=key(list(map(ep,rows[idx])))
        assert len(k)==53 and k not in signatures
        signatures.add(k)
    fs=faces();local_models=[]
    with tempfile.TemporaryDirectory(prefix='q8-27-') as folder:
        t=Path(folder);exe=t/'checker'
        subprocess.run(['gcc','-O2','-std=gnu99',str(HERE/'source/drat-trim.c'),'-o',str(exe)],check=True,capture_output=True)
        for r in d['cases']:
            idx=r['row']; assert rows[idx]==r['support']
            c,geom=physical.make(idx,None,spins=False,roots_mode='empties')
            cnf=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,l))+' 0\n' for l in c.cl)).encode()
            assert sha(cnf)==r['cnf_sha256'] and c.n==r['variables'] and len(c.cl)==r['clauses'] and geom==r['geometry']
            physical_clauses(c,rows[idx],fs,geom)
            if r['status']=='UNSAT':
                proof=gzip.decompress((HERE/'proofs'/f'{idx}.drat.gz').read_bytes())
                assert sha(proof)==r['proof_sha256'] and len(proof)==r['proof_bytes']
                f=t/'f';p=t/'p';f.write_bytes(cnf);p.write_bytes(proof)
                log=subprocess.check_output([str(exe),str(f),str(p)]);assert b's VERIFIED' in log
            elif r['status']=='SAT':
                assert gate_model(c,r['local_positive_edges'])
                threshold,n=budget(rows[idx],r['local_positive_edges'],fs)
                assert threshold>=683 and n==geom['charge_vertices']
                local_models.append([idx,len(r['local_positive_edges']),threshold])
            else:assert r['status']=='UNKNOWN'
    cpu=resource.getrusage(resource.RUSAGE_CHILDREN)
    return dict(status_counts=dict(Counter(r['status'] for r in d['cases'])),unprocessed=d['unprocessed'],
        distinct_canonical_orbits=len(signatures),disjoint_counts=list(map(len,blocks)),local_models=local_models,
        cpu_seconds=round(time.process_time()+cpu.ru_utime+cpu.ru_stime,4),wall_seconds=round(time.monotonic()-st,4),
        max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,cpu.ru_maxrss))
if __name__=='__main__':print(json.dumps(check()))
