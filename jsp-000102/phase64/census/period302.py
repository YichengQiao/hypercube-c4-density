"""Try all size-14 opposite heavy holes invariant under the surviving period."""
from collections import Counter
from pathlib import Path
import argparse, json, gzip, subprocess, tempfile, resource, time
D=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');o=p.parse_args()
    cs=json.loads((D/'facet302.json').read_bytes())['classes'];periods=[]
    for g in cs:
        w=g[6];p=[t for t in range(1,64) if all(((w>>x)^(w>>(x^t)))&1==0 for x in range(64))]
        assert p in ([],[56]);periods.append(p)
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'period';subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'period302.cpp','-o',exe],check=True)
        proc=subprocess.run([exe],input=(D.parents[1]/'phase63/transfer/caps.txt').read_bytes(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    print(proc.stderr.decode().strip(),flush=True)
    stream=proc.stdout;ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('cpu',round(time.process_time()+ch.ru_utime+ch.ru_stime,3),'wall',round(time.monotonic()-start,3),'rss_kib',ch.ru_maxrss,flush=True)
    rows=stream.splitlines();data=dict(fixed_half_periods=periods,tested=3365856,open=len(rows))
    assert all(len(w)==16 and int(w,16).bit_count()==14 for w in rows)
    for path,raw in [(D/'period302.json',json.dumps(data,indent=1).encode()+b'\n'),(D/'period302-open.txt.gz',stream)]:
        if o.record:path.write_bytes(gzip.compress(raw,mtime=0) if path.suffix=='.gz' else raw)
        else:assert (gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_bytes())==raw
if __name__=='__main__':main()
