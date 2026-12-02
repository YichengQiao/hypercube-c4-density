"""Compare each physical 53-square set with earlier, excluded isometry classes."""
from collections import Counter
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import time
from zipfile import ZipFile
from far import HERE,J,key,ep

def words(path):
    if path.is_file():data=path.read_bytes()
    else:
        with ZipFile(J/"phase59/upstream/support.zip") as z:
            data=z.read(path.relative_to(J.parent).as_posix())
    return [tuple(map(int,line.split())) for line in gzip.decompress(data).splitlines()]
def chart(w):return key([ep(e) for e in w])[0]
def splits(k):
    f=[divmod(c,256) for c in k]
    return [(sum(bool(a&(1<<i)) for v,a in f),sum(not ((a|v)&(1<<i)) for v,a in f)) for i in range(8)]
def main(record):
    start=time.process_time()
    cache={}
    def look(w):
        if w not in cache:cache[w]=chart(w)
        return cache[w]
    prior={}
    for k,file in [
        ("distance_two_or_more",J/"phase53/finite/distant/g9-16-k4-r.txt.gz"),
        ("adjacent",J/"phase59/adjacent/g9-16-k4-r.txt.gz"),
        ("independent",J/"phase59/triads/independent-words.txt.gz"),
        ("four_other_pairs",J/"phase53/finite/g9-16.txt.gz")]:
        for i,w in enumerate(words(file)):
            prior.setdefault(look(w),(k,i))
    report={};unique=[];sources={}
    for d in (6,5,4,3,2):
        rows=[];counts=Counter()
        for i,w in enumerate(words(HERE/f"d{d}.txt.gz")):
            s=look(w);p=splits(s)
            assert min(v for v,h in p)==9 and len(s)==53
            small={min(h,44-h) for v,h in p if v==9}
            if small&{14,20,22}:tag=["older_split",min(small&{14,20,22})]
            elif s in prior:tag=list(prior[s])
            elif s in sources:tag=["new",sources[s]]
            else:
                tag=["new",len(unique)];sources[s]=len(unique);unique.append(w)
            rows.append(tag);counts[tag[0]]+=1
        report[str(d)]=dict(counts=dict(counts),routes=rows)
    raw=b"".join((" ".join(map(str,w))+"\n").encode() for w in unique)
    report["new_distinct"]=len(unique);report["raw_sha256"]=hashlib.sha256(raw).hexdigest()
    jp=HERE/"coverage.json";wp=HERE/"residual.txt.gz"
    if record:
        jp.write_text(json.dumps(report,separators=(",",":"))+"\n");wp.write_bytes(gzip.compress(raw,mtime=0))
    else:
        assert json.loads(jp.read_bytes())==report and gzip.decompress(wp.read_bytes())==raw
    print({str(d):report[str(d)]["counts"] for d in (6,5,4,3,2)},len(unique),"CPU",round(time.process_time()-start,3))
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");main(p.parse_args().record)

