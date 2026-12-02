"""Exhaust all three-point shores on each minimal eight-edge upper-facet support."""
import argparse
import json
import math
from pathlib import Path
import resource
import subprocess as sp
import tempfile
import time

HERE = Path(__file__).resolve().parent
J = HERE.parents[1]
def run(record):
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        for dest,rel in [("ternary.cpp","phase13/q8audit/ternary.cpp"),("alternative.cpp","phase39/slices/alternative.cpp")]:
            archived=HERE/dest
            if record and not archived.exists():
                archived.write_bytes((J/rel).read_bytes())
        tern=(HERE/"ternary.cpp").read_text().split("vector<Shape> images")[0]
        (t/"ternary.hpp").write_text(tern.replace("array<unsigned short,8>","array<uint64_t,8>").replace("best.fill(65535)","best.fill(UINT64_MAX)"))
        seed=(HERE/"alternative.cpp").read_text().split("    set<Key> wanted;")[0]
        (t/"seed.cpp").write_text(seed+'for(auto &[key,s]:layer){for(int e:s){auto[x,i]=edges[e];cout<<8*x+i<<" ";}cout<<"\\n";}}\n')
        for target,src in [("seed",t/"seed.cpp"),("census",HERE/"census.cpp")]:
            sp.run(["g++","-O3","-std=c++20",str(src),"-o",str(t/target)],check=True)
        raw=sp.check_output([t/"seed","8","28"])
        words=[list(map(int,r.split())) for r in raw.splitlines()]
        assert len(words)==len(set(tuple(sorted(w)) for w in words))
        for w in words:
            squares=set()
            assert len(w)==len(set(w))==8
            for e in w:
                x,d=divmod(e,8)
                for i in range(7):
                    if d!=i:
                        a=(1<<i)|(1<<d)
                        squares.symmetric_difference_update([(x&~a,a)])
            assert len(squares)==28
        out=sp.check_output([t/"census"],input=raw)
    rows=[]
    for line in out.splitlines():
        a,b,c,maximum,*hist=map(int,line.split())
        cut=21-2*[a,b,c].count(1)
        required=sorted({(8+cut-h)//2 for h in [11,13]} & set(range(9)))
        assert sum(hist)>0 and max(i for i,v in enumerate(hist) if v)==maximum
        rows.append(dict(distances=[a,b,c],cut=cut,required=required,maximum=maximum,
                         histogram=hist,qualifying=sum(hist[q] for q in required)))
    assert sum(sum(z["histogram"]) for z in rows)==len(words)*math.comb(128,3)
    result=dict(seeds=words,rows=rows)
    receipt=HERE/"census.json"
    if record:
        receipt.write_text(json.dumps(result,indent=1)+"\n")
    else:
        assert json.loads(receipt.read_bytes())==result
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    print("upper supports",len(words),"shore orbits",len(rows),"remaining",
          [(z["distances"],z["qualifying"]) for z in rows if z["qualifying"]],
          "CPU seconds",round(time.process_time()+u.ru_stime+u.ru_utime,3),"max KiB",u.ru_maxrss)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    run(parser.parse_args().record)

