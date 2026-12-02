"""Recompute each capacity, compare the independent optimum, and audit both witnesses."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import resource
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
INPUT = HERE.parent / "transfer"


def cpu():
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time() + children.ru_utime + children.ru_stime


def physical(d, holes, cap, bot, top, *, by_axis=False):
    n = 1 << d
    edges = [(x, x ^ (1 << k)) for x in range(n) for k in range(d) if not (x >> k & 1)]
    if by_axis:
        edges.sort(key=lambda e: (e[0] ^ e[1], e[0]))
    assert 0 <= bot < 1 << len(edges) and 0 <= top < 1 << len(edges)
    selected = set()
    for side, mask in enumerate((bot, top)):
        selected.update((x + side*n, y + side*n) for i, (x,y) in enumerate(edges) if mask>>i&1)
    assert len(selected) == cap
    selected.update((x,x+n) for x in range(n) if not (holes>>x&1))
    assert len(selected) == cap + n - holes.bit_count()
    # For each opposite pair at Hamming distance two, determine its two
    # common neighbours directly. This checks all squares of the glued cube.
    for x in range(2*n):
        for y in range(x+1,2*n):
            diff=x^y
            if diff.bit_count()!=2 or x&diff: continue
            step=diff&-diff
            u,v=x^step,y^step
            assert not all(e in selected for e in ((x,u),(u,y),(x,v),(v,y)))


def reps(d):
    n=1<<d
    maps=[]
    for p in permutations(range(d)):
        img=[sum(((x>>i)&1)<<p[i] for i in range(d)) for x in range(n)]
        for t in range(n):
            move=[1<<(y^t) for y in img]
            maps.append(move)
    covered=set(); out=[]
    for m in range(1<<n):
        if m in covered: continue
        bits=[x for x in range(n) if m>>x&1]
        orbit={sum(a[x] for x in bits) for a in maps}
        assert not covered.intersection(orbit)
        covered.update(orbit);out.append(m)
    assert len(covered)==1<<n
    return out


def run():
    receipt={}
    with tempfile.TemporaryDirectory(prefix="q8-phase63-local-") as tmp:
        exe=Path(tmp)/"maxima"
        t=cpu(); subprocess.run(["g++","-std=c++20","-O3",str(HERE/"maxima.cpp"),"-o",str(exe)],check=True)
        direct=Path(tmp)/"direct"
        subprocess.run(["g++","-std=c++20","-O3",str(HERE/"direct.cpp"),"-o",str(direct)],check=True)
        build=cpu()-t
        for d in (3,4):
            start=cpu()
            file=INPUT/f"d{d}.json"
            original=json.loads(file.read_bytes())["rows"]
            masks=reps(d);assert masks==[r[0] for r in original]
            p=subprocess.run([str(exe),str(d)],input="".join(f"{m}\n" for m in masks),
                             text=True,capture_output=True,check=True)
            rows=[list(map(int,l.split())) for l in p.stdout.splitlines()]
            assert len(rows)==len(original)
            for (m,best,first,second),(m0,a,_) in zip(rows,original):
                assert m==m0 and best==a[0]
                physical(d,m,best,first,second)
                physical(d,m,*a,by_axis=True)
            subset=[(m,k) for m,k,_,_ in rows if d==3 or k>=45]
            repeat=subprocess.run([str(direct),str(d)],input="".join(f"{m} {k}\n" for m,k in subset),
                                  text=True,capture_output=True,check=True)
            pairs=[list(map(int,s.split())) for s in repeat.stdout.splitlines()]
            assert [p[0] for p in pairs]==[m for m,_ in subset]
            receipt[str(d)]={"rows":rows,"maximal_counts":p.stderr.splitlines(),"direct_dense_count_and_max":repeat.stderr.strip(),
                "direct_labeled_pairs_tested":pairs,"upper_histogram":
                {str(k):v for k,v in sorted(Counter(r[1] for r in rows).items())},"input_sha256":sha256(file.read_bytes()).hexdigest(),
                "cpu_seconds":round(cpu()-start,4)}
        receipt["compile_seconds"]=round(build,4)
        receipt["compiler"]=subprocess.check_output(["g++","-dumpfullversion"],text=True).strip()
        receipt["peak_process_KiB"]=max(resource.getrusage(k).ru_maxrss for k in
            (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))
    return receipt


def checks(x):
    return {d:{key:v for key,v in x[d].items() if key!="cpu_seconds"} for d in ("3","4")}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    result=run(); path=HERE/"replay.json"
    if args.record: path.write_text(json.dumps(result,separators=(",",":"),sort_keys=True)+"\n")
    else: assert checks(result)==checks(json.loads(path.read_bytes()))
    print("capacities",*[len(result[d]["rows"]) for d in ("3","4")],"CPU",*[result[d]["cpu_seconds"] for d in ("3","4")])

