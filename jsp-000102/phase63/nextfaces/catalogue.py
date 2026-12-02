"""Offline verification of every 55- and 56-edge Q5 representative and labelled orbit size."""
from collections import Counter
from pathlib import Path
import hashlib,json,resource,subprocess,tempfile,time,sys
P=Path(__file__).resolve().parent
DIGEST='def1d2f039be2c4856d1c76175e4583e60a48e7311364971ddd0a87958250a78'
def locked():
    blob=(P/'high-five.json').read_bytes();assert hashlib.sha256(blob).hexdigest()==DIGEST
    return json.loads(blob)
def run(record):
    start=time.monotonic();cpu=time.process_time()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'catalog';subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',P/'catalogue.cpp','-o',exe],check=True)
        proc=subprocess.run([exe],check=True,capture_output=True)
    rows=[]
    for line in proc.stdout.splitlines():
        k,a,b,n=map(int,line.split());rows.append([k,a|b<<64,n])
    assert sorted(rows)==locked()
    facts=dict(catalogue_sha256=DIGEST,prior_full_receipt_sha256='603376db33d96343f0003add18964aca1b0b0d957423d8b8f273838e54da4191',
               anchors=list(map(int,proc.stderr.split())),orbits=[sum(r[0]==k for r in rows) for k in (55,56)],
               labelled=[sum(n for j,w,n in rows if j==k) for k in (55,56)])
    dest=P/'catalogue.json';u=resource.getrusage(resource.RUSAGE_CHILDREN)
    if record:dest.write_text(json.dumps(dict(checked=facts,cpu=round(time.process_time()-cpu+u.ru_utime+u.ru_stime,3),
            wall=round(time.monotonic()-start,3),peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),indent=1)+'\n')
    else:assert facts==json.loads(dest.read_bytes())['checked']
    print(facts)
if __name__=='__main__':run('--record' in sys.argv)
