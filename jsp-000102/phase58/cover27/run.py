"""Generate the 27 candidate-corner raw formulas or cold-check the separate archive."""
from collections import Counter
from pathlib import Path
import argparse,gzip,hashlib,json,resource,subprocess,sys,tempfile,time
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
C=HERE.parent/'closure'
sys.path.insert(0,str(C))
from batch import BASE,PARENT,formula,check_proof,model_check,put,encode,usage,sha,physical
Z=HERE/'cover27.zip'
MAN=HERE/'manifest.json'
LIMIT=12_000_000

def source_files():
    sdk=physical.PROJECT/'proof/q6_recheck'
    return {'source/physical.py':Path(physical.__file__).read_bytes(),'source/standard.py':(C/'offline.py').read_bytes(),
            'source/canonical_key.py':(BASE/'canonical_key.py').read_bytes(),
            'source/remaining.txt.gz':(BASE.parent/'phase56/ledger/remaining.txt.gz').read_bytes(),
            'source/prior-cover.json':(BASE/'cover/independent.json').read_bytes(),
            'source/phase57-manifest.json':PARENT.read_bytes(),
            'source/phase58-manifest.json':(C/'corner-manifest.json').read_bytes(),
            'source/drat-trim.c':(sdk/'drat-trim.c').read_bytes(),'source/DRAT-LICENSE':(sdk/'LICENSE').read_bytes(),
            'verify.py':(HERE/'verify.py').read_bytes(),
            'HOW-TO.txt':b'Run python3 -B verify.py after extracting. Python 3.10+ and GCC suffice. Formula: physical.make(row, None, spins=False, roots_mode="empties"). These proofs use no four-edge-transversal theorem; its previous row list selects the test set only. See METHOD.md.\n',
            'METHOD.md':(HERE/'SCOPE27.md').read_bytes()}

def discover():
    from pysat.solvers import Glucose4
    if Z.exists() or MAN.exists():raise SystemExit('immutable existing results')
    files=source_files()
    assert sha(files['source/phase57-manifest.json'])=='359da5f007288494b9065b81d0556c9ec5723bd03bdea93191a02c5e0eec7c07'
    assert sha(files['source/phase58-manifest.json'])=='642d69e074de2298f6b9e61bacf27554fae852b3e0e78fad7ae49a2baa453c32'
    scoped=sorted(r['row'] for r in json.loads(files['source/prior-cover.json'])['rows'])
    assert len(scoped)==len(set(scoped))==27
    st=time.monotonic();cpu=usage();rows=[];size=0;stop=None
    with tempfile.TemporaryDirectory(prefix='phase58-27-') as temp:
        t=Path(temp);exe=t/'checker';src=physical.PROJECT/'proof/q6_recheck/drat-trim.c'
        subprocess.run(['gcc','-O2','-std=gnu99',str(src),'-o',str(exe)],check=True,capture_output=True)
        tmp=HERE/'cover27.partial'
        with ZipFile(tmp,'w') as z:
            for idx in scoped:
                if usage()-cpu>41:
                    stop='19 CPU seconds reserved for cold replay';break
                c,raw,e=formula(idx);begin=time.process_time()
                with Glucose4(bootstrap_with=c.cl,with_proof=True) as s:
                    s.conf_budget(20000)
                    result=s.solve_limited();e['status']={False:'UNSAT',True:'SAT',None:'UNKNOWN'}[result]
                    e['conflicts']=s.accum_stats()['conflicts']
                    if result is False:
                        proof=('\n'.join(s.get_proof())+'\n').encode(); packed=gzip.compress(proof,compresslevel=6,mtime=0)
                        if size+len(packed)>LIMIT-850000:
                            stop='compressed archive reserve';break
                        assert proof.splitlines()[-1]==b'0'
                        check_proof(t,raw,proof,exe)
                        put(z,f'proofs/{idx}.drat.gz',packed);size+=len(packed)
                        e.update(proof_bytes=len(proof),proof_sha256=sha(proof))
                    elif result is True:
                        m=s.get_model();e['local_positive_edges']=[a for a in physical.edges if m[a]==a+1]
                        model_check(c,e['local_positive_edges'])
                e['python_solver_serialization_cpu_seconds']=round(time.process_time()-begin,5)
                rows.append(e); print(idx,e['status'],e['conflicts'],flush=True)
            d=dict(cases=rows,scope=scoped,unprocessed=scoped[len(rows):],stop=stop,conflict_budget=20000,
                source_hashes={k:sha(v) for k,v in files.items()},
                ledger_sha256='64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea')
            buf=encode(d);put(z,'manifest.json',buf)
            for name,data in files.items():put(z,name,data)
        assert tmp.stat().st_size<=LIMIT
        tmp.replace(Z);MAN.write_bytes(buf)
    receipt=dict(status_counts=dict(Counter(r['status'] for r in rows)),unprocessed=d['unprocessed'],
                cpu_seconds=round(usage()-cpu,4),wall_seconds=round(time.monotonic()-st,4),
                max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),
                archive_sha256=sha(Z.read_bytes()),archive_bytes=Z.stat().st_size,manifest_sha256=sha(MAN.read_bytes()))
    (HERE/'discovery.json').write_bytes(encode(receipt));print(receipt)

def cold(path):
    start=usage();wall=time.monotonic();d=json.loads(MAN.read_bytes());disc=json.loads((HERE/'discovery.json').read_bytes())
    assert sha(Z.read_bytes())==disc['archive_sha256'] and sha(MAN.read_bytes())==disc['manifest_sha256']
    with tempfile.TemporaryDirectory(prefix='cube58-27-cold-') as tmp,ZipFile(Z) as z:
        files=source_files(); names={'manifest.json'}|set(files)|{f"proofs/{r['row']}.drat.gz" for r in d['cases'] if r['status']=='UNSAT'}
        assert len(z.namelist())==len(names) and set(z.namelist())==names
        assert all(z.read(k)==v for k,v in files.items()) and z.read('manifest.json')==MAN.read_bytes()
        z.extractall(tmp);result=json.loads(subprocess.check_output([sys.executable,'-B','verify.py'],cwd=tmp))
    result.update(total_cpu_seconds=round(usage()-start,4),total_wall_seconds=round(time.monotonic()-wall,4),
                  archive_sha256=disc['archive_sha256'])
    if path:path.write_bytes(encode(result))
    print(result)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--discover',action='store_true');p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    if a.discover:discover()
    else:cold(a.receipt)
