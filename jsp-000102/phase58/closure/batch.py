"""Bounded all-role raw/corner certification on all 349 pending stage-57 local models."""
from collections import Counter
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from zipfile import ZIP_STORED,ZIP_DEFLATED,ZipFile,ZipInfo
from check import BASE,HERE,physical,sha,usage

PARENT=BASE/'extension/full-manifest.json'
PARENT_SHA='359da5f007288494b9065b81d0556c9ec5723bd03bdea93191a02c5e0eec7c07'
PILOT_SHA='ce589b6762c8f5e4d2fc7379f924bbacababaa62be8c478709f50276e7c7b5a4'
MAN=HERE/'corner-manifest.json'
Z=HERE/'corner-certificates.zip'
DISC=HERE/'batch-discovery.json'
LIMIT=100_000_000


def encode(obj):return (json.dumps(obj,separators=(',',':'))+'\n').encode()


def inputs():
    raw=PARENT.read_bytes();assert sha(raw)==PARENT_SHA
    all_cases=json.loads(raw)['cases']
    ids=[r['row'] for r in all_cases if r['status']=='SAT']
    prior={r['row'] for r in all_cases if r['status']=='UNSAT'}
    assert len(ids)==len(set(ids))==349 and len(prior)==183 and not set(ids)&prior
    raw=(HERE/'ablation-cases.json').read_bytes();assert sha(raw)==PILOT_SHA
    pilot=[r for r in json.loads(raw)['cases'] if r['mode']=='raw_corners']
    assert [p['row'] for p in pilot]==ids[:8]
    return ids,pilot


def source_files():
    loc=physical.PROJECT/'proof/q6_recheck'
    return {
        'verify.py':(HERE/'offline.py').read_bytes(),
        'HOW-TO.txt':b'Unpack and run python3 -B verify.py on Linux or WSL. Python 3.10+ and GCC are sufficient.\n',
        'source/physical.py':Path(physical.__file__).read_bytes(),
        'source/canonical_key.py':(BASE/'canonical_key.py').read_bytes(),
        'source/drat-trim.c':(loc/'drat-trim.c').read_bytes(),
        'source/DRAT-LICENSE':(loc/'LICENSE').read_bytes(),
        'source/remaining.txt.gz':(BASE.parent/'phase56/ledger/remaining.txt.gz').read_bytes(),
        'parent-manifest.json':PARENT.read_bytes(),
        'pilot-cases.json':(HERE/'ablation-cases.json').read_bytes(),
        'proof-scope.md':(HERE/'SCOPE.md').read_bytes()}


def put(z,key,val):
    zi=ZipInfo(key,(2026,12,3,0,0,0))
    enc=ZIP_STORED if key.endswith('.gz') else ZIP_DEFLATED
    z.writestr(zi,val,compress_type=enc,compresslevel=6 if enc==ZIP_DEFLATED else None)


def formula(i):
    c,geom=physical.make(i,None,spins=False,roots_mode='empties')
    raw=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in c.cl)).encode()
    return c,raw,dict(row=i,support=physical.readrow(i),geometry=geom,variables=c.n,clauses=len(c.cl),cnf_sha256=sha(raw))


def check_proof(t,raw,data,exe):
    f=t/'in.cnf';g=t/'proof.drat';f.write_bytes(raw);g.write_bytes(data)
    out=subprocess.check_output([str(exe),str(f),str(g)],stderr=subprocess.STDOUT)
    assert b's VERIFIED' in out


def model_check(c,edges):
    assert len(edges)==len(set(edges)) and set(edges)<=set(physical.edges)
    m=c.extend_raw(edges)
    assert all(any(m[abs(l)]==(l>0) for l in r) for r in c.cl)


def discovery():
    from pysat.solvers import Glucose4
    if Z.exists() or MAN.exists():raise SystemExit('immutable release already exists')
    ids,pilot=inputs();wall=time.monotonic();cpu=usage();done=[];batches=[];size=0;stop=None
    with tempfile.TemporaryDirectory(prefix='phase58-raw-') as d:
        t=Path(d);checker=t/'drat-trim';src=physical.PROJECT/'proof/q6_recheck/drat-trim.c'
        subprocess.run(['gcc','-O2','-std=gnu99',str(src),'-o',str(checker)],check=True,capture_output=True)
        out=HERE/'corner-certificates.partial'
        with ZipFile(out,'w') as z:
            for pos,idx in enumerate(ids):
                if usage()-cpu>425:
                    stop='reserved 175 CPU seconds for independent cold replay';break
                c,raw,rec=formula(idx)
                compressed=None
                if pos<len(pilot):
                    p=pilot[pos]
                    assert all(p[k]==v for k,v in rec.items() if k!='support')
                    rec.update({k:p[k] for k in ('status','conflicts','proof_sha256','proof_bytes','solver_cpu_seconds')})
                    compressed=(HERE/'proofs'/f'{idx}-raw_corners.drat.gz').read_bytes()
                else:
                    st=time.process_time()
                    with Glucose4(bootstrap_with=c.cl,with_proof=True) as s:
                        s.conf_budget(20000);ans=s.solve_limited()
                        rec.update(status={False:'UNSAT',True:'SAT',None:'UNKNOWN'}[ans],conflicts=s.accum_stats()['conflicts'])
                        if ans is False:
                            data=('\n'.join(s.get_proof())+'\n').encode()
                            assert data.splitlines()[-1]==b'0'
                            compressed=gzip.compress(data,compresslevel=6,mtime=0)
                            rec.update(proof_sha256=sha(data),proof_bytes=len(data))
                        elif ans is True:
                            m=s.get_model()
                            rec['local_positive_edges']=[e for e in physical.edges if m[e]==e+1]
                    rec['solver_cpu_seconds']=round(time.process_time()-st,5)
                if compressed:
                    data=gzip.decompress(compressed)
                    assert sha(data)==rec['proof_sha256'] and len(data)==rec['proof_bytes']
                    check_proof(t,raw,data,checker)
                    if size+len(compressed)>LIMIT-1_200_000:
                        stop='reserved space for indices and replay sources';break
                    put(z,f'proofs/{idx}.drat.gz',compressed);size+=len(compressed)
                elif rec['status']=='SAT':model_check(c,rec['local_positive_edges'])
                done.append(rec)
                if len(done)%32==0 or len(done)==349:
                    summary=[len(done),dict(Counter(x['status'] for x in done)),size,round(usage()-cpu,4)]
                    batches.append(summary);print('processed',summary,flush=True)
            book=dict(target=683,directions='arbitrary',role='variable',roots='possible empty square corners and switched endpoints',
                parent_manifest_sha256=PARENT_SHA,pilot_sha256=PILOT_SHA,raw_ledger_sha256='64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea',
                physical_code_sha256=sha(Path(physical.__file__).read_bytes()),checker_sha256=sha(src.read_bytes()),
                conflict_budget=20000,scope=ids,unprocessed=ids[len(done):],stop=stop,cases=done)
            serialized=encode(book);put(z,'corner-manifest.json',serialized)
            for key,val in source_files().items():put(z,key,val)
        assert out.stat().st_size<=LIMIT
        out.replace(Z);MAN.write_bytes(serialized)
    receipt=dict(batches=batches,status_counts=dict(Counter(x['status'] for x in done)),
        wall_seconds=round(time.monotonic()-wall,4),cpu_seconds=round(usage()-cpu,4),
        max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),
        zip_bytes=Z.stat().st_size,zip_sha256=sha(Z.read_bytes()),manifest_sha256=sha(MAN.read_bytes()))
    DISC.write_bytes(encode(receipt));print('completed',receipt,flush=True)


def cold(output):
    ids,pilot=inputs();st=time.monotonic();cpu=usage()
    previous=json.loads(DISC.read_bytes())
    assert sha(Z.read_bytes())==previous['zip_sha256'] and sha(MAN.read_bytes())==previous['manifest_sha256']
    with tempfile.TemporaryDirectory(prefix='cube58-raw-cold-') as d,ZipFile(Z) as z:
        t=Path(d);book=json.loads(MAN.read_bytes());done=book['cases']
        assert z.read('corner-manifest.json')==MAN.read_bytes()
        src=source_files()
        assert all(z.read(k)==v for k,v in src.items())
        filenames=set(src)|{'corner-manifest.json'}|{f'proofs/{r["row"]}.drat.gz' for r in done if r['status']=='UNSAT'}
        assert filenames==set(z.namelist()) and len(z.namelist())==len(filenames)
        z.extractall(t)
        printed=subprocess.check_output([sys.executable,'-B','verify.py'],cwd=t,text=True)
        base=json.loads(printed.splitlines()[-1])
    result=base|dict(archive_sha256=previous['zip_sha256'],manifest_sha256=previous['manifest_sha256'],
        total_wall_seconds=round(time.monotonic()-st,4),total_cpu_seconds=round(usage()-cpu,4))
    if output:output.write_bytes(encode(result))
    print(result,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--discover',action='store_true');p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    if a.discover:discovery()
    else:cold(a.receipt)
