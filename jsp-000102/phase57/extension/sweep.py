"""Serial certification of the physical relaxation for the remaining A-parity catalogue."""
from collections import Counter
from pathlib import Path
import argparse
import gzip
import importlib.util
import json
import resource
import shutil
import subprocess
import tempfile
import time
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo

from run import BUDGET, FULL_LEDGER_SHA, HERE, PHASE, atom_files, digest, physical, selected, solve, verify

PILOT_SHA='de578b01b6f5eabd104123ff2e8b47301f493c1a151c1a0fa843a3be7c7e0f7c'
PILOT_COLD_SHA='bfccd8f34e4eb9361a791921dc203ebd06d719555e578e3a62bb1f4518eccee5'
Z=HERE/'certificates.zip'
MAN=HERE/'full-manifest.json'
REPORT=HERE/'sweep-discovery.json'
LIMIT=90_000_000

def standalone_files():
    src=physical.PROJECT/'proof/q6_recheck'
    intro=('Unpack this archive and run python3 -B verify.py from the extracted folder on Linux or WSL.\n'
           'Requires Python 3.10+ and GCC. No SAT solver or network is needed.\n'
           'source/DRAT-LICENSE accompanies the C drat-trim checker by Marijn Heule and Nathan Wetzler.\n'
           'The physical encoding, bounded-search scope and proof interpretation are in METHOD.md.\n')
    return {'verify.py':(HERE/'standalone.py').read_bytes(),'HOW-TO.txt':intro.encode(),
            'source/physical.py':Path(physical.__file__).read_bytes(),
            'source/remaining.txt.gz':(PHASE.parent/'phase56/ledger/remaining.txt.gz').read_bytes(),
            'source/prior-cover.json':(PHASE/'cover/independent.json').read_bytes(),
            'source/drat-trim.c':(src/'drat-trim.c').read_bytes(),'source/DRAT-LICENSE':(src/'LICENSE').read_bytes(),
            'METHOD.md':(HERE/'METHOD.md').read_bytes()}


def usage():
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+child.ru_utime+child.ru_stime


def zipput(z,name,data,compression=ZIP_DEFLATED):
    item=ZipInfo(name,date_time=(2026,12,3,0,0,0))
    z.writestr(item,data,compress_type=compression,compresslevel=6 if compression==ZIP_DEFLATED else None)


def encoded(x):
    return (json.dumps(x,separators=(',',':'))+'\n').encode()


def common():
    pilot=(HERE/'cases.json').read_bytes()
    assert digest(pilot)==PILOT_SHA and digest((HERE/'cold.json').read_bytes())==PILOT_COLD_SHA
    cases=json.loads(pilot)['cases']
    rows=selected()
    assert len(rows)==len(set(rows))==532
    assert rows[:32]==[c['row'] for c in cases]
    assert len({tuple(c['support']) for c in cases})==32
    return rows,cases


def compiler(tmp):
    path=physical.PROJECT/'proof/q6_recheck/drat-trim.c'
    exe=tmp/'drat-trim'
    subprocess.run(['gcc','-O2','-std=gnu99',str(path),'-o',str(exe)],check=True,capture_output=True)
    return exe,digest(path.read_bytes())


def discovery():
    rows,pilot=common()
    start=usage();wall=time.monotonic();rows_done=[];total_compressed=0;stop=None
    if MAN.exists() or Z.exists():raise SystemExit('release already exists; use default read-only verification')
    batches=[]
    with tempfile.TemporaryDirectory(prefix='ext57-proof-') as name:
        t=Path(name)
        tmpzip=HERE/'certificates.partial'
        exe,checker=compiler(t)
        with ZipFile(tmpzip,'w') as z:
            for pos,idx in enumerate(rows):
                if usage()-start>=475:
                    stop='discovery CPU reserve reached';break
                c,raw,record=atom_files(idx)
                if pos<len(pilot):
                    old=pilot[pos]
                    assert all(old[k]==v for k,v in record.items())
                    record=old
                    if record['status']=='UNSAT':shutil.copyfile(HERE/'proofs'/f'{idx}.drat.gz',t/f'{idx}.drat.gz')
                else:
                    record.update(solve(idx,c,t))
                checked=verify(idx,c,raw,record,t,exe,t)
                assert checked!='bounded search only' or record['status']=='UNKNOWN'
                if record['status']=='UNSAT':
                    fp=t/f'{idx}.drat.gz'; proof=fp.read_bytes()
                    # Seven decimal MB reserved for the manifest, catalogue and ZIP metadata.
                    if total_compressed+len(proof)>LIMIT-7_000_000:
                        stop='compressed proof budget reached';break
                    zipput(z,f'proofs/{idx}.drat.gz',proof,ZIP_STORED)
                    total_compressed+=len(proof);fp.unlink()
                rows_done.append(record)
                if len(rows_done)%32==0 or len(rows_done)==len(rows):
                    stats=dict(Counter(r['status'] for r in rows_done))
                    batches.append([len(rows_done),stats,round(usage()-start,4),total_compressed])
                    print('processed',*batches[-1],flush=True)
            compact=dict(
                ledger_uncompressed_sha256=FULL_LEDGER_SHA,eligible_parity=560,prior_cover_rows=27,
                prior_unconditional_row=401,pilot_cases_sha256=PILOT_SHA,pilot_cold_sha256=PILOT_COLD_SHA,
                generator_sha256=digest(Path(physical.__file__).read_bytes()),checker_sha256=checker,
                conflict_budget_per_row=BUDGET,scope_indices=rows,unprocessed_indices=rows[len(rows_done):],
                stop=stop,cases=rows_done)
            mb=encoded(compact)
            zipput(z,'full-manifest.json',mb)
            zipput(z,'pilot-cases.json',(HERE/'cases.json').read_bytes())
            zipput(z,'pilot-cold.json',(HERE/'cold.json').read_bytes())
            for name,data in standalone_files().items():zipput(z,name,data)
        assert tmpzip.stat().st_size<=LIMIT
        tmpzip.replace(Z);MAN.write_bytes(mb)
    rec=dict(batches=batches,wall_seconds=round(time.monotonic()-wall,4),cpu_seconds=round(usage()-start,4),
             max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),
             certificate_zip_bytes=Z.stat().st_size,archive_sha256=digest(Z.read_bytes()),
             full_manifest_sha256=digest(MAN.read_bytes()),stop=stop)
    REPORT.write_bytes(encoded(rec))
    print('discovery',rec,flush=True)


def cold(receipt):
    rows,pilot=common()
    start=usage();wall=time.monotonic()
    m=json.loads(MAN.read_bytes());rec=json.loads(REPORT.read_bytes())
    assert digest(MAN.read_bytes())==rec['full_manifest_sha256'] and digest(Z.read_bytes())==rec['archive_sha256']
    cases=m['cases']
    assert m['generator_sha256']==digest(Path(physical.__file__).read_bytes())
    assert m['scope_indices']==rows and [e['row'] for e in cases]==rows[:len(cases)]
    assert m['unprocessed_indices']==rows[len(cases):] and cases[:len(pilot)]==pilot
    assert len(cases)==len({tuple(e['support']) for e in cases})
    controls=[]
    with tempfile.TemporaryDirectory(prefix='ext57-cold-') as name,ZipFile(Z) as z:
        t=Path(name);exe,checker=compiler(t)
        assert checker==m['checker_sha256']
        entries={f'proofs/{e["row"]}.drat.gz' for e in cases if e['status']=='UNSAT'}
        files=standalone_files()
        assert set(z.namelist())==entries|{'full-manifest.json','pilot-cases.json','pilot-cold.json'}|set(files)
        assert len(z.namelist())==len(set(z.namelist()))
        assert all(z.read(n)==v for n,v in files.items())
        assert z.read('full-manifest.json')==MAN.read_bytes()
        assert digest(z.read('pilot-cases.json'))==PILOT_SHA and digest(z.read('pilot-cold.json'))==PILOT_COLD_SHA
        spec=importlib.util.spec_from_file_location('extension_physical_controls',HERE/'controls.py')
        ctrl=importlib.util.module_from_spec(spec);spec.loader.exec_module(ctrl)
        squares=ctrl.faces()
        for i,e in enumerate(cases):
            idx=e['row'];c,raw,expected=atom_files(idx)
            assert all(e[k]==v for k,v in expected.items())
            if e['status']=='UNSAT':
                fp=t/f'{idx}.drat.gz';fp.write_bytes(z.read('proofs/'+fp.name))
            verify(idx,c,raw,e,t,exe,t)
            if e['status']=='SAT':
                costs=ctrl.physical_cost(e['local_positive_edges'],e['support'],squares)
                assert costs['selected_edges']<683
                controls.append([idx,costs])
            if (i+1)%128==0:print('cold',i+1,flush=True)
    result=dict(status_counts=dict(Counter(e['status'] for e in cases)),
                checked_indices=[e['row'] for e in cases],remaining=m['unprocessed_indices'],
                archive_sha256=rec['archive_sha256'],manifest_sha256=rec['full_manifest_sha256'],
                pilot_unchanged=True,verified_uncompressed_proof_bytes=sum(e.get('proof_bytes',0) for e in cases),
                exact_local_controls=controls,cpu_seconds=round(usage()-start,4),
                wall_seconds=round(time.monotonic()-wall,4),
                max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
    if receipt:receipt.write_bytes(encoded(result))
    print({k:v for k,v in result.items() if k not in ('checked_indices','exact_local_controls')})


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--discover',action='store_true')
    parser.add_argument('--receipt',type=Path)
    args=parser.parse_args()
    if args.discover:discovery()
    else:cold(args.receipt)
