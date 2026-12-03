"""Build the six-cube atlas and all distinguished-axis crossing-mask projections."""
import sys,json,gzip,tempfile,subprocess,resource,time,argparse
from pathlib import Path
from collections import Counter
from itertools import permutations
D=Path(__file__).resolve().parent
def canonical_masks():
    seen={}
    steps=[[x^1 for x in range(32)]]+[[x^(3<<k) if ((x>>k)^(x>>(k+1)))&1 else x for x in range(32)] for k in range(4)]
    tables=[[[sum(1<<p[j+8*i] for j in range(8) if m>>j&1) for m in range(256)] for i in range(4)] for p in steps]
    def rep(m):
        if m not in seen:
            orbit={m};queue=[m]
            for u in queue:
                for t in tables:
                    v=t[0][u&255]|t[1][u>>8&255]|t[2][u>>16&255]|t[3][u>>24]
                    if v not in orbit:orbit.add(v);queue.append(v)
            key=min(orbit);seen.update(dict.fromkeys(orbit,key))
        return seen[m]
    return rep,seen
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--record",action="store_true");o=ap.parse_args()
    start=time.monotonic();mrep,seen=canonical_masks()
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/"canon";subprocess.run(["g++","-std=c++20","-O3","-march=native",D/"canon.cpp","-o",exe],check=True)
        for n in (132,131):
            src=gzip.decompress((D/f"anchored{n}.txt.gz").read_bytes())
            buf=subprocess.check_output([exe],input=src)
            rows=[list(map(int,r.split())) for r in buf.splitlines()]
            assert sum(r[7] for r in rows)==len(src.splitlines())
            patterns=Counter();labels=Counter();keys={}
            for at,row in enumerate(rows):
                graph=row[:6];s=tuple(sorted(w.bit_count() for w in graph));assert sum(s)==n
                patterns[s]+=1;labels[s]+=row[6]
                for k,w in enumerate(graph):keys.setdefault(mrep((1<<32)-1-w),[at,k])
            value={"graphs":rows,"spectra":[[list(s),n,labels[s]] for s,n in sorted(patterns.items())],
                   "crossing_masks":[[w,*ref] for w,ref in sorted(keys.items())]}
            name=D/f"atlas{n}.json.gz";packed=json.dumps(value,separators=(",",":")).encode()
            if o.record:name.write_bytes(gzip.compress(packed,mtime=0))
            else:assert gzip.decompress(name.read_bytes())==packed
            print(n,"classes",len(rows),"labelled",sum(labels.values()),"spectra",sorted(patterns.items()),
                "hole shapes",len(keys),sorted(Counter(w.bit_count() for w in keys).items()),flush=True)
    c=resource.getrusage(resource.RUSAGE_CHILDREN);print("cpu",round(time.process_time()+c.ru_utime+c.ru_stime,3),"wall",round(time.monotonic()-start,3),"peak_kib",max(c.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
if __name__=="__main__":main()
