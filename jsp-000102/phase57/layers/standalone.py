"""Replay the 133 local facets without any external DATA; optionally replay the larger library."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from critical import matching, variants

UPSTREAM = "37e1dfb3dfd1c2e869d55a13567d65d3bcb2ddc279fae0eb7d58ae3077eeaf0c"
START = "00ba0454a85c3db7ecf4a76d76468ac9d2e4eb73c4fac189740272ff8cd4b6b4"


def square_counts(graph, dim):
    assert all(0 <= a < b < 2**dim and (a ^ b).bit_count() == 1 for a, b in graph)
    hist = Counter()
    for i, j in combinations((1 << i for i in range(dim)), 2):
        for x in range(2**dim):
            if x & (i | j):
                continue
            face = ((x,x+i), (x,x+j), (x+i,x+i+j), (x+j,x+i+j))
            hist[sum(e in graph for e in face)] += 1
    return [hist[i] for i in range(5)]


def adjacent_word(graph):
    word = bytearray(128)
    for a, b in graph:
        word[a] |= a ^ b
        word[b] |= a ^ b
    return bytes(word)


def fingerprint(word):
    degrees = [x.bit_count() for x in word]
    neighbors = [[v ^ (1 << i) for i in range(7) if b & (1 << i)] for v, b in enumerate(word)]
    first = [sum(degrees[v] for v in n) for n in neighbors]
    second = [sum(first[v] for v in n) for n in neighbors]
    return tuple(sorted(zip(degrees,first,second)))


def isometric(a, b):
    # With the image of origin fixed, list all possible images of its seven axes.
    origin = min(range(128), key=lambda x: a[x].bit_count())
    for target in range(128):
        if a[origin].bit_count() != b[target].bit_count():
            continue
        choices = [[j for j in range(7)
                    if (a[origin] >> i & 1) == (b[target] >> j & 1)
                    and a[origin ^ 1 << i].bit_count() == b[target ^ 1 << j].bit_count()]
                   for i in range(7)]
        for axes in product(*choices):
            if len(set(axes)) < 7:
                continue
            perm = [sum((x >> i & 1) << j for i,j in enumerate(axes)) for x in range(128)]
            if all(perm[a[x]] == b[target ^ perm[origin ^ x]] for x in range(128)):
                return True
    return False


def run_local(work):
    seed = (HERE / "one-square.edges").read_bytes()
    assert sha256(seed).hexdigest() == START
    target = {tuple(map(int,l.split())) for l in seed.splitlines()}
    assert len(target) == len(seed.splitlines()) == 683
    assert square_counts(target,8) == [0,295,6,1490,1]
    assert sorted(Counter((a ^ b).bit_length() for a,b in target).values()) == [85]*7+[88]
    for program in ("local", "critical_scan"):
        subprocess.run(["g++","-O3","-mpopcnt","-std=c++20",HERE/(program+".cpp"),"-o",work/program],check=True)
    graphs = []
    words = []
    buckets = defaultdict(list)
    nodes = []
    fingerprints = []
    for side in (0,1):
        original = {(x-128*side,y-128*side) for x,y in target if x>>7 == y>>7 == side}
        assert len(original) == 299
        output = subprocess.check_output([work/"local","8",str(side),"220000000"], input=seed)
        head, *lines = output.splitlines()
        status,radius,part,visited,pruned,count = head.split()
        assert (status,int(radius),int(part),int(count)) == (b"COMPLETE",8,side,len(lines))
        edits = []
        for line in lines:
            a, d, *codes = map(int,line.split())
            assert a == d <= 8 and len(codes) == a+d
            edits.append([codes[:a],codes[a:]])
            edges = [(e//8,e//8 ^ (1 << (e%8))) for e in codes]
            add, remove = set(edges[:a]), set(edges[a:])
            assert add.isdisjoint(original) and remove <= original
            g = (original-remove) | add
            assert len(g)==299 and square_counts(g,7)[4]==0
            word = adjacent_word(g)
            bucket = buckets[fingerprint(word)]
            assert all(not isometric(word,other) for other in bucket)
            bucket.append(word)
            graphs.append(g)
            words.append(word)
        assert edits == json.loads((HERE/f"facet-{side}.json").read_bytes())
        nodes.append([int(visited),int(pruned),len(lines)])
        fingerprints.append(sha256(output).hexdigest())
    assert [s[2] for s in nodes] == [46,87]
    # Every pair of these 133 labelled representatives is examined up to interchange.
    payload = [f"{len(words)} 0"]
    for w in words:
        banks = [sum(1<<(v%64) for v in range(128) if v.bit_count()%2==0 and (w[v]>>i&1)) for i in range(7)]
        payload.append(" ".join(map(str,banks)))
    results = subprocess.check_output([work/"critical_scan"],input=("\n".join(payload)+"\n").encode())
    hits, totals = [], []
    for line in results.decode().splitlines():
        label,*r = line.split()
        (hits if label=="critical" else totals).append(list(map(int,r)))
    assert len(hits)==1
    i,j,heavy,shift,nu,*p = hits[0]
    translate = lambda v: shift ^ sum((v >> k & 1) << a for k,a in enumerate(p))
    lower = graphs[i]
    upper = {tuple(sorted((translate(x),translate(y)))) for x,y in graphs[j]}
    assert len(matching(lower&upper)) == nu == 44
    choices = list(variants(lower,upper))
    assert len(choices)==1
    e,I = choices[0]
    assert len(I)==85
    reconstructed = lower | {(x+128,y+128) for x,y in upper} | {(x,x+128) for x in I}
    assert square_counts(reconstructed,8) == [0,295,6,1490,1]
    # The original near-graph is itself a feasible one-square choice, and uniqueness
    # up to simultaneous isometry was just proved without a fixed orientation.
    return {"source_sha256":START,"nodes_pruned_outputs":nodes,"local_log_sha256":fingerprints,
            "distinct_local_orbits":len(graphs),"threshold_counts":totals,
            "critical":[i,j,heavy,shift,nu,p],"critical_edge":list(e),"connector_choices":len(choices),
            "critical_histogram":square_counts(reconstructed,8)}


def full_replay(work, source):
    if sha256(source.read_bytes()).hexdigest() != UPSTREAM:
        raise SystemExit("Upstream archive SHA-256 differs from the recorded phase-56 release.")
    upstream = work / "full"
    with ZipFile(source) as z:
        z.extractall(upstream)
    # The earlier minimal ZIP predates the physical formal directory. Both
    # scripts below use a byte-identical duplicate of the public control.
    formal = upstream / "jsp-000102/phase56/formal"
    formal.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "one-square.edges", formal / "A-one-square.edges")
    layers = upstream / "jsp-000102/phase57/layers"
    layers.mkdir(parents=True)
    names = ("replay.py","audit.py","critical.py","critical.json","complete.json","audit.json",
             "one-square.edges","facet-0.json","facet-1.json","local.cpp","critical_scan.cpp")
    for name in names:
        shutil.copyfile(HERE/name,layers/name)
    for script in ("replay.py","audit.py"):
        subprocess.run([sys.executable,"-B",layers/script],cwd=layers,check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--upstream-zip",type=Path,help="Optional SHA-256-pinned phase-56 native ZIP for both full pool checks.")
    p.add_argument("--record",action="store_true",help=argparse.SUPPRESS)
    a = p.parse_args()
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="q8-layers-offline-") as tmp:
        result = run_local(Path(tmp))
        usage = [resource.getrusage(k) for k in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)]
        cost = dict(cpu_s=sum(u.ru_utime+u.ru_stime for u in usage),wall_s=time.monotonic()-start,
                    peak_rss_kib=max(u.ru_maxrss for u in usage))
        dest = HERE/"standalone.json"
        if a.record:
            dest.write_text(json.dumps(dict(checked=result,cost=cost),indent=2)+"\n")
        else:
            assert result==json.loads(dest.read_bytes())["checked"]
        print(json.dumps(dict(checked=result,cost=cost)),flush=True)
        if a.upstream_zip:
            full_replay(Path(tmp),a.upstream_zip.resolve())


if __name__=="__main__":
    main()
