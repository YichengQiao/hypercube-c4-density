"""Unpack certificates.zip and run 'python3 -B verify.py' on Linux. No solver is required."""
from collections import Counter
from pathlib import Path
import gzip
import hashlib
import json
import resource
import subprocess
import sys
import tempfile
import time

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'source'))
import physical

def sha(data):
    return hashlib.sha256(data).hexdigest()

def run():
    start=time.monotonic()
    m=json.loads((ROOT/'full-manifest.json').read_bytes())
    assert sha((ROOT/'source/physical.py').read_bytes())==m['generator_sha256']
    assert sha((ROOT/'source/drat-trim.c').read_bytes())==m['checker_sha256']
    data=gzip.decompress((ROOT/'source/remaining.txt.gz').read_bytes())
    assert sha(data)==m['ledger_uncompressed_sha256']
    rows=[list(map(int,line.split())) for line in data.splitlines()]
    assert len(rows)==3521
    physical.readrow=lambda i:rows[i]
    prior={r['row'] for r in json.loads((ROOT/'source/prior-cover.json').read_bytes())['rows']}
    assert len(prior)==27 and 401 not in prior
    selected=[]
    for i,T in enumerate(rows):
        parity=sum(sum(e%8==d for e in T)%2 for d in range(8))
        if parity in (1,7) and i not in prior and i!=401:
            selected.append(i)
    assert len(selected)==532 and len(selected)==len(set(selected))
    assert selected==m['scope_indices']
    cases=m['cases']
    assert [e['row'] for e in cases]+m['unprocessed_indices']==selected
    assert len(cases)==len({tuple(e['support']) for e in cases})
    pilot=(ROOT/'pilot-cases.json').read_bytes()
    assert sha(pilot)==m['pilot_cases_sha256'] and cases[:32]==json.loads(pilot)['cases']
    assert sha((ROOT/'pilot-cold.json').read_bytes())==m['pilot_cold_sha256']
    paths={ROOT/'proofs'/f"{e['row']}.drat.gz" for e in cases if e['status']=='UNSAT'}
    assert paths==set((ROOT/'proofs').glob('*.drat.gz'))
    with tempfile.TemporaryDirectory(prefix='q8-cold-') as name:
        t=Path(name);exe=t/'checker'
        subprocess.run(['gcc','-O2','-std=gnu99',str(ROOT/'source/drat-trim.c'),'-o',str(exe)],check=True,capture_output=True)
        for i,e in enumerate(cases):
            idx=e['row'];assert rows[idx]==e['support']
            c,geo=physical.make(idx,None,spins=False,roots_mode='endpoints')
            raw=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in c.cl)).encode()
            assert sha(raw)==e['cnf_sha256'] and geo==e['geometry']
            assert (c.n,len(c.cl))==(e['variables'],e['clauses'])
            if e['status']=='UNSAT':
                proof=gzip.decompress((ROOT/'proofs'/f'{idx}.drat.gz').read_bytes())
                assert len(proof)==e['proof_bytes'] and sha(proof)==e['proof_sha256']
                (t/'formula').write_bytes(raw);(t/'proof').write_bytes(proof)
                out=subprocess.check_output([str(exe),str(t/'formula'),str(t/'proof')],stderr=subprocess.STDOUT)
                assert b's VERIFIED' in out
            elif e['status']=='SAT':
                edges=e['local_positive_edges']
                assert len(set(edges))==len(edges) and set(edges)<=set(physical.edges)
                model=c.extend_raw(edges)
                assert all(any(model[abs(x)]==(x>0) for x in clause) for clause in c.cl)
            else:
                assert e['status']=='UNKNOWN'
            if (i+1)%128==0:print('checked',i+1,flush=True)
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    return dict(cases=len(cases),statuses=dict(Counter(c['status'] for c in cases)),
        remaining_ids=m['unprocessed_indices'],wall_seconds=round(time.monotonic()-start,3),
        cpu_seconds=round(time.process_time()+usage.ru_stime+usage.ru_utime,3),
        peak_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,usage.ru_maxrss))

if __name__=='__main__':
    print(json.dumps(run()))
