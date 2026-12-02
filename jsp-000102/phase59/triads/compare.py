"""Compare every A-compatible independent shore against the two-point-shore catalogue."""
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import time
import argparse
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
key=runpy.run_path(str(J/"phase57/canonical_key.py"))["key"]
def entries(path):
    if path.is_file():
        data=path.read_bytes()
    else:
        with ZipFile(HERE.parent/"upstream/support.zip") as z:
            data=z.read(path.relative_to(J.parent).as_posix())
    for line in gzip.decompress(data).splitlines():
        w=list(map(int,line.split()))
        yield key([(e//8,e//8^(1<<(e%8))) for e in w])[0],w
def main(record):
    start=time.process_time()
    source=HERE/"independent-words.txt.gz"
    candidates=dict(entries(source))
    overlap={}
    for name,path in [("adjacent",J/"phase59/adjacent/g9-16-k4-r.txt.gz"),
                      ("distant",J/"phase53/finite/distant/g9-16-k4-r.txt.gz")]:
        for i,(sig,_) in enumerate(entries(path)):
            if sig in candidates:overlap.setdefault(sig,{})[name]=i
    residual=[w for sig,w in candidates.items() if sig not in overlap]
    result=[{"word":w,"matches":overlap.get(sig,{})} for sig,w in candidates.items()]
    receipt=HERE/"comparisons.json"
    if record:
        receipt.write_text(json.dumps(result,separators=(",",":"))+"\n")
    else:
        assert json.loads(receipt.read_bytes())==result
    print("total",len(candidates),"overlap",len(overlap),"residual",len(residual),"CPU",round(time.process_time()-start,3))
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");main(p.parse_args().record)

