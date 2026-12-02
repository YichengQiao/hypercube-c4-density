"""Join full square sets by verified cube isometries and compute disjoint coverage."""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
J = HERE.parents[1]
spec = importlib.util.spec_from_file_location("canonical", J / "phase57/canonical_key.py")
canonical = importlib.util.module_from_spec(spec)
spec.loader.exec_module(canonical)
SOURCES = {
    "adjacent": J / "phase59/adjacent/g9-16-k4-r.txt.gz",
    "distant": J / "phase53/finite/distant/g9-16-k4-r.txt.gz",
    "far": J / "phase53/finite/far/g9-16.txt.gz",
    "four": J / "phase53/finite/g9-16.txt.gz",
    "distance_two_residual": J / "phase56/ledger/remaining.txt.gz",
}
def chart(word):
    pairs = [(e//8, (e//8)^(1<<(e%8))) for e in word]
    sig,(shift,axes) = canonical.key(pairs)
    faces = set()
    for x,y in pairs:
        for i in range(8):
            a = x ^ y
            if a != 1<<i:
                mask = a | 1<<i
                faces.symmetric_difference_update([(x & ~mask, mask)])
    ix = [sum(((v>>old)&1)<<new for new,old in enumerate(axes)) for v in range(256)]
    image = tuple(sorted((ix[(x^shift)&~a]<<8) | ix[a] for x,a in faces))
    assert len(faces) == 53 and image == sig and sorted(axes) == list(range(8))
    splits = []
    for i in range(8):
        bit = 1<<i
        crossing = sum(bool(a & bit) for _,a in faces)
        assert crossing >= 9
        if crossing == 9:
            lower = sum(not a&bit and not x&bit for x,a in faces)
            splits.append(min(lower,44-lower))
    parity = set()
    for _,a in faces:
        parity.symmetric_difference_update([a])
    return sig, bool(set(splits) & {14,20,22}), len(parity) == 7

def main(record):
    start = time.process_time()
    charts = defaultdict(dict)
    hashes = {}
    cache = {}
    for name,path in SOURCES.items():
        if path.exists():
            packed = path.read_bytes()
        else:
            with ZipFile(HERE.parent / "upstream/support.zip") as z:
                packed = z.read(path.relative_to(J.parent).as_posix())
        data = gzip.decompress(packed)
        hashes[name] = hashlib.sha256(data).hexdigest()
        own = set()
        for i,r in enumerate(data.splitlines()):
            word = tuple(sorted(map(int,r.split())))
            if word not in cache:
                cache[word] = chart(word)
            sig,oldsplit,admit = cache[word]
            assert sig not in own
            own.add(sig)
            charts[sig][name] = i
            assert charts[sig].setdefault("oldsplit",oldsplit) == oldsplit
            assert charts[sig].setdefault("admit",admit) == admit
    adj = json.loads((J/"phase59/adjacent/counts.json").read_bytes())
    fresh = set(adj["all_new_ids"])
    compatible = set(adj["A_parity_ids_among_new"])
    intersection,domains,by_source,seen = 0,Counter(),Counter(),set()
    for sig,ch in charts.items():
        a,d = "adjacent" in ch, "distant" in ch
        if not a and not d:
            continue
        intersection += a and d
        source = "both" if a and d else "adjacent_only" if a else "distant_only"
        category = next((k for k in ["oldsplit","four","far","distance_two_residual"] if ch.get(k) is True or (k != "oldsplit" and k in ch)), "new_adjacent")
        if category == "new_adjacent":
            assert a and not d and ch["adjacent"] in fresh
            assert ch["admit"] == (ch["adjacent"] in compatible)
            seen.add(ch["adjacent"])
        domains[category,ch["admit"]] += 1
        by_source[source,ch["admit"]] += 1
    assert seen == fresh
    def table(cnt):
        return {name: {"total":cnt[name,False]+cnt[name,True], "A_parity":cnt[name,True]}
                for name in sorted({k for k,b in cnt})}
    total = sum(domains.values())
    assert total == adj["total"] + 7022 - intersection
    report = dict(sha256_uncompressed=hashes, total_union=total,
                  intersection=intersection, membership=table(by_source), coverage=table(domains))
    out = HERE/"coverage.json"
    if record:
        out.write_text(json.dumps(report,indent=2)+"\n")
    else:
        assert json.loads(out.read_bytes()) == report
    print(json.dumps(report), "CPU seconds",round(time.process_time()-start,3),flush=True)

if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--record",action="store_true")
    main(ap.parse_args().record)

