"""Build exact phase-57 physical relaxation DIMACS and independently check every final status."""
from collections import Counter
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import resource
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
PHASE = HERE.parent
sys.path.insert(0, str(PHASE / 'spins'))
import physical

BUDGET = 20000
FULL_LEDGER_SHA = '64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def selected():
    old = PHASE.parent / 'phase56'
    raw = gzip.decompress((old/'ledger/remaining.txt.gz').read_bytes())
    assert digest(raw) == FULL_LEDGER_SHA
    admitted = []
    for idx,line in enumerate(raw.splitlines()):
        axes = Counter(e % 8 for e in map(int,line.split()))
        if sum(v % 2 for v in axes.values()) in (1,7):
            admitted.append(idx)
    ledger = json.loads((old/'profile/batch-input.json').read_bytes())
    assert len(admitted) == 560 and admitted == ledger['admitted_row_indices']
    prior = {r['row'] for r in json.loads((PHASE/'cover/independent.json').read_bytes())['rows']}
    assert len(prior) == 27 and 401 not in prior
    return [idx for idx in admitted if idx not in prior and idx != 401]


def atom_files(index):
    c,geom = physical.make(index,None,spins=False,roots_mode='endpoints')
    buf = (f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in c.cl)).encode()
    support = physical.readrow(index)
    assert len(set(support)) == 15 and geom['r']=='variable' and geom['eligible_empty']==53
    return c,buf,dict(row=index,support=support,variables=c.n,clauses=len(c.cl),cnf_sha256=digest(buf),
        geometry=geom)


def write_gz(path,data):
    path.write_bytes(gzip.compress(data,compresslevel=6,mtime=0))


def signed_model(c,edges):
    assert all(e in physical.edges for e in edges) and len(set(edges))==len(edges)
    model=c.extend_raw(edges)
    assert all(any(model[abs(lit)] == (lit>0) for lit in clause) for clause in c.cl)


def solve(idx,c,directory):
    import pysat
    from pysat.solvers import Glucose4
    start=time.process_time()
    with Glucose4(bootstrap_with=c.cl,with_proof=True) as s:
        s.conf_budget(BUDGET)
        result=s.solve_limited()
        info={'status':{None:'UNKNOWN',False:'UNSAT',True:'SAT'}[result],
              'requested_conflicts':BUDGET,'conflicts':s.accum_stats()['conflicts'],
              'solver':'Glucose4 / python-sat '+pysat.__version__}
        if result is False:
            proof=('\n'.join(s.get_proof())+'\n').encode()
            assert proof.splitlines()[-1]==b'0'
            info.update(proof_sha256=digest(proof),proof_bytes=len(proof))
            write_gz(directory/f'{idx}.drat.gz',proof)
        elif result is True:
            m=s.get_model()
            assert all(any(m[abs(l)-1]==l for l in cl) for cl in c.cl)
            info['local_positive_edges']=[e for e in physical.edges if m[e]==e+1]
            signed_model(c,info['local_positive_edges'])
    info['solver_cpu_seconds']=round(time.process_time()-start,5)
    return info


def verify(idx,c,raw,entry,directory,exe,tmp):
    if entry['status']=='UNSAT':
        proof=gzip.decompress((directory/f'{idx}.drat.gz').read_bytes())
        assert len(proof)==entry['proof_bytes'] and digest(proof)==entry['proof_sha256']
        f=tmp/'in.cnf'; p=tmp/'certificate.drat';f.write_bytes(raw);p.write_bytes(proof)
        out=subprocess.check_output([str(exe),str(f),str(p)],stderr=subprocess.STDOUT)
        assert b's VERIFIED' in out
        return 'drat-trim VERIFIED'
    if entry['status']=='SAT':
        signed_model(c,entry['local_positive_edges'])
        return 'all DIMACS clauses checked after extending the stored physical bits'
    assert entry['status']=='UNKNOWN'
    return 'bounded search only'


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--discover',type=int,choices=[8,32],help='discover and store the first N rows')
    ap.add_argument('--receipt',type=Path)
    args=ap.parse_args()
    rows=selected()
    assert len(rows)==532
    source=HERE/'cases.json'
    proofs=HERE/'proofs'
    if args.discover:proofs.mkdir(exist_ok=True)
    old=json.loads(source.read_bytes()) if source.exists() else {}
    if not args.discover and not old:raise SystemExit('missing cases.json')
    cases=old.get('cases',[])
    take=args.discover or len(cases)
    assert [r['row'] for r in cases]==rows[:len(cases)] and len(cases)<=take
    origin=time.monotonic();child0=resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu0=time.process_time()
    source_code=physical.PROJECT/'proof/q6_recheck/drat-trim.c'
    receipts=[]
    with tempfile.TemporaryDirectory(prefix='cube57-extension-') as d:
        tmp=Path(d); exe=tmp/'drat-trim'
        subprocess.run(['gcc','-O2','-std=gnu99',str(source_code),'-o',str(exe)],check=True,capture_output=True)
        for i,idx in enumerate(rows[:take]):
            c,raw,expected=atom_files(idx)
            if i>=len(cases):
                cases.append({**expected,**solve(idx,c,proofs)})
            entry=cases[i]
            assert all(entry[k]==v for k,v in expected.items())
            checked=verify(idx,c,raw,entry,proofs,exe,tmp)
            receipts.append([idx,checked])
            print(idx,entry['status'],entry['conflicts'],entry['solver_cpu_seconds'],checked,flush=True)
    if args.discover:
        source.write_text(json.dumps(dict(cases=cases,remaining_input=len(rows)),indent=1)+'\n')
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    result=dict(checked=receipts,status_counts=dict(Counter(r['status'] for r in cases)),
        input_ledger_sha256=FULL_LEDGER_SHA,mother_generator_sha256=digest(Path(physical.__file__).read_bytes()),
        checker_source_sha256=digest(source_code.read_bytes()),case_file_sha256=digest(source.read_bytes()),
        cpu_seconds=round(time.process_time()-cpu0+child.ru_utime+child.ru_stime-child0.ru_utime-child0.ru_stime,4),
        wall_seconds=round(time.monotonic()-origin,4),
        max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,child.ru_maxrss))
    print(result['status_counts'],result['cpu_seconds'],result['wall_seconds'],result['max_rss_kib'])
    if args.receipt:args.receipt.write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':
    main()
