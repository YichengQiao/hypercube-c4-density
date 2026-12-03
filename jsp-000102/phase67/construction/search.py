"""Fixed-input nested Q6 to Q7 to Q8 construction and exact relative-translation scans."""
import argparse
import hashlib
import gzip
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
OLD=HERE.parents[1]/"phase64/layers"
sys.path.insert(0,str(OLD))

def source_data():
    import gallery, physical
    alternate=HERE.parents[1]/"phase66/construction/alternate.edges"
    others,hashes=gallery.prior()
    roots=[]
    for f in [OLD/"control.edges",alternate]:
        roots.extend(gallery.word(g) for g in physical.shores(physical.read(f),7))
        hashes[f.name]=hashlib.sha256(f.read_bytes()).hexdigest()
    # Include every labelled Q7 shore from all stage64 deposited Q8 edge lists
    # (all eight possible cuts). Place these after the locked historical gallery.
    extra=[]
    for f in sorted(OLD.glob("*.edges")):
        graph=physical.read(f)
        for d in range(8):extra.extend(gallery.word(g) for g in physical.shores(graph,d))
    return b"".join(roots+others+extra),hashes

def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--record",action="store_true")
    parser.add_argument("--limit",type=int,default=1024);parser.add_argument("--prepare",action="store_true")
    parser.add_argument("--pool",action="store_true");args=parser.parse_args()
    assert not(args.prepare and args.pool)
    timer=time.monotonic();c=cpu()
    with tempfile.TemporaryDirectory() as tmp:
        temp=Path(tmp)
        if not args.pool:
            data,hashes=source_data();(temp/"inputs").write_bytes(data)
        subprocess.run(["g++","-std=c++20","-O3",str(HERE/"nested.cpp"),"-o",str(temp/"nested")],check=True)
        corpus=HERE/"nested-banks.gz"
        if args.pool:
            (temp/"bankin").write_bytes(gzip.decompress(corpus.read_bytes()))
            argv=["--scan",str(temp/"pairs"),str(temp/"log"),str(temp/"bankin")]
        else:argv=[str(temp/"inputs"),str(temp/"pairs"),str(temp/"log"),str(args.limit)]
        env=os.environ.copy()
        if args.prepare:env["STAGE67_BANKS_ONLY"]="1"
        subprocess.run([str(temp/"nested"),*argv],check=True,env=env)
        lines=(temp/"log").read_text().splitlines();pairs=(temp/"pairs").read_text().splitlines()
        if not args.pool:
            bank=(temp/"pairs.bank").read_bytes()
            if args.record:corpus.write_bytes(gzip.compress(bank,mtime=0))
            assert bank==gzip.decompress(corpus.read_bytes())
    best={}
    for l in pairs:
        p,k,m,t,a,b=l.split()
        best[f"{p}-{k}"]=dict(matching=int(m),translation=int(t),left=a,right=b)
    result=dict(banks=[[int(v) for v in l.split()[1:]] for l in lines if l.startswith("P ")])
    if not args.pool:result.update(input_sha256=hashlib.sha256(data).hexdigest(),inputs=hashes,words=len(data)//128,
                donor_limit=args.limit,anchors=[[int(v) for v in l.split()[1:]] for l in lines if l.startswith("A ")])
    if not args.prepare:result.update(scans=[[int(v) for v in l.split()[1:]] for l in lines if l.startswith("C ")],best=best)
    usage=dict(cpu_seconds=round(cpu()-c,3),wall_seconds=round(time.monotonic()-timer,3),
               peak_individual_kib=max(resource.getrusage(w).ru_maxrss for w in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    record=HERE/"search.json"
    if args.record and not(args.pool or args.prepare):record.write_text(json.dumps(dict(checked=result,usage=usage),indent=1)+"\n")
    else:
        full=json.loads(record.read_bytes())["checked"]
        assert all(full[k]==v for k,v in result.items())
    print(result["banks"],result.get("scans"),usage)

if __name__=="__main__":main()
