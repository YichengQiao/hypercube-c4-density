"""Bounded, serial discovery. The default replay in verify.py uses no SAT solver."""
from pathlib import Path
from zipfile import ZIP_STORED,ZIP_DEFLATED,ZipFile,ZipInfo
import argparse,gzip,json,resource,sys,time
from encoder import HERE,INPUT,BOOK,IDS,NEW,WORD_SHA,BOOK_SHA,physical,formula,sha,short

STEM=HERE/'progress.zip'
MAN=HERE/'manifest.json'
FIN=HERE/'certificates.zip'

def put(z,name,data):
    zi=ZipInfo(name,(2026,12,3,0,0,0))
    method=ZIP_STORED if name.endswith('.gz') else ZIP_DEFLATED
    z.writestr(zi,data,compress_type=method,compresslevel=None if method==ZIP_STORED else 6)

def sources():
    j=HERE.parents[1];sdk=physical.PROJECT/'proof/q6_recheck'
    return {'verify.py':(HERE/'verify.py').read_bytes(),'encoder.py':(HERE/'encoder.py').read_bytes(),
      'source/physical.py':Path(physical.__file__).read_bytes(),'source/canonical_key.py':(j/'phase57/canonical_key.py').read_bytes(),
      'source/words.gz':INPUT.read_bytes(),'source/counts.json':BOOK.read_bytes(),
      'source/old-short.gz':(j/'phase53/finite/g9-16.txt.gz').read_bytes(),
      'source/old-distant.gz':(j/'phase53/finite/distant/g9-16.txt.gz').read_bytes(),
      'source/drat-trim.c':(sdk/'drat-trim.c').read_bytes(),'source/DRAT-LICENSE':(sdk/'LICENSE').read_bytes(),
      'scope.md':(HERE/'SCOPE.md').read_bytes(),
      'HOW-TO.txt':b'Extract this ZIP into an empty directory. Run python3 -B verify.py on Linux/WSL with Python 3.10+ and GCC. No solver or network is needed for replay.\n'}

def main():
    from pysat.solvers import Glucose4
    ap=argparse.ArgumentParser();ap.add_argument('--pilot',action='store_true')
    ap.add_argument('--seconds',type=float,default=158)
    a=ap.parse_args();record=HERE/'pilot.json'
    if FIN.exists():raise SystemExit('The released archive already exists.')
    if a.pilot:
        assert not STEM.exists() and not record.exists()
        old=[];prior=0
    else:
        priorbook=json.loads(record.read_bytes()); old=priorbook['cases'];prior=priorbook['cpu_seconds']
        assert [r['row'] for r in old]==IDS[:4] and STEM.is_file()
    cpu=time.process_time(); begun=time.monotonic();rows=old.copy();stop=None
    with ZipFile(STEM,'w' if a.pilot else 'a') as z:
        size=sum(q.compress_size for q in z.infolist())
        assert set(z.namelist())=={f'proofs/{r["row"]}.drat.gz' for r in old if r['status']=='UNSAT'}
        for i in IDS[len(old):4 if a.pilot else len(IDS)]:
            if prior+time.process_time()-cpu>=a.seconds:
                stop='time reserved for independent verification';break
            c,r,data=formula(i);ts=time.process_time()
            with Glucose4(bootstrap_with=c.cl,with_proof=True) as s:
                s.conf_budget(20000);v=s.solve_limited()
                r.update(status={False:'UNSAT',True:'SAT',None:'UNKNOWN'}[v],
                         conflicts=s.accum_stats()['conflicts'])
                if v is False:
                    proof=('\n'.join(s.get_proof())+'\n').encode()
                    assert proof.splitlines()[-1]==b'0'
                    cmp=gzip.compress(proof,compresslevel=4,mtime=0)
                    if size+len(cmp)>64_400_000:stop='compressed release size reserve';break
                    size+=len(cmp);put(z,f'proofs/{i}.drat.gz',cmp)
                    r.update(proof_bytes=len(proof),proof_sha256=sha(proof))
                if v is True:
                    model=s.get_model();g=[e for e in physical.edges if model[e]==e+1]
                    val=c.extend_raw(g)
                    assert all(any(val[abs(x)]==(x>0) for x in cl) for cl in c.cl)
                    r.update(local_positive_edges=g)
            r['solver_and_serialization_cpu_seconds']=round(time.process_time()-ts,5)
            rows.append(r)
            if a.pilot or len(rows)%16==0:
                print(len(rows),i,r['status'],r['conflicts'],size,round(prior+time.process_time()-cpu,3),flush=True)
        if a.pilot:
            assert len(rows)==4
            summary=dict(cases=rows,cpu_seconds=round(time.process_time()-cpu,4),
                         wall_seconds=round(time.monotonic()-begun,4),compressed_proof_bytes=size)
            record.write_bytes(short(summary));return
        files=sources()
        manifest=dict(scope=IDS,unprocessed=IDS[len(rows):],cases=rows,conflict_limit=20000,
              source_hashes={k:sha(v) for k,v in files.items()},pilot_sha256=sha(record.read_bytes()),
              stop=stop,words_sha256=WORD_SHA,counts_sha256=BOOK_SHA)
        b=short(manifest);put(z,'manifest.json',b);put(z,'pilot.json',record.read_bytes())
        for k,v in files.items():put(z,k,v)
    assert STEM.stat().st_size<=65_000_000;STEM.replace(FIN);MAN.write_bytes(b)
    measured=dict(cpu_seconds=round(prior+time.process_time()-cpu,4),
        wall_seconds_after_pilot=round(time.monotonic()-begun,4),max_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        archive_bytes=FIN.stat().st_size,archive_sha256=sha(FIN.read_bytes()),manifest_sha256=sha(b),processed=len(rows))
    (HERE/'discovery.json').write_bytes(short(measured));print(measured)

if __name__=='__main__':main()
