"""Rebuild the adjacent two-vertex shore only; all outputs stay beside this file."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import resource
import runpy
import time
from itertools import combinations

HERE = Path(__file__).resolve().parent
J = HERE.parents[1]
OLD = J / "phase53/finite"
api = runpy.run_path(str(OLD / "sub.py"), run_name="fixed_shore")
options = argparse.ArgumentParser()
options.add_argument("--record", action="store_true")
options.add_argument("--geometry", action="store_true")
args = options.parse_args()


def rows(path):
    return [tuple(map(int, line.split())) for line in gzip.decompress(path.read_bytes()).splitlines()]


def parity(word):
    mask = 0
    for edge in word:
        mask ^= 1 << (edge % 8)
    return mask.bit_count()


def physical(word):
    squares = set()
    assert len(set(word)) == len(word) == 15
    for edge in word:
        vertex, axis = divmod(edge, 8)
        assert vertex < 256 and not vertex & (1 << axis)
        for other in range(8):
            if other == axis:
                continue
            directions = (1 << axis) | (1 << other)
            square = (vertex & ~directions, directions)
            if square in squares:
                squares.remove(square)
            else:
                squares.add(square)
    axis_counts = [sum(bool(d & (1 << i)) for _, d in squares) for i in range(8)]
    assert len(squares) == 53 and min(axis_counts) == 9
    # Count each of the 28 pair types on the actual syndrome, separately
    # from computing repair-column parity by XOR of edge directions.
    odd_pair_types = set()
    for _, d in squares:
        odd_pair_types.symmetric_difference_update([d])
    side = sum((sum(e % 8 == i for e in word) % 2) << i for i in range(8))
    predicted = {(1 << i) | (1 << j) for i, j in combinations(range(8), 2)
                 if ((side >> i) ^ (side >> j)) & 1}
    assert odd_pair_types == predicted
    lower = [sum(not d & (1 << i) and not x & (1 << i) for x, d in squares)
             for i in range(8)]
    assert any(axis_counts[i] == 9 and lower[i] in (16, 28) for i in range(8))
    return {min(lower[i], 44-lower[i]) for i in range(8) if axis_counts[i] == 9}


def cpu():
    own = resource.getrusage(resource.RUSAGE_SELF)
    child = resource.getrusage(resource.RUSAGE_CHILDREN)
    return own.ru_utime + own.ru_stime + child.ru_utime + child.ru_stime


def write_or_compare(name, value):
    dest = HERE / name
    if args.record:
        dest.write_text(json.dumps(value, indent=2) + "\n")
    else:
        assert json.loads(dest.read_text()) == value


def main():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    start = time.monotonic()
    opt = argparse.Namespace(group="adjacent", record=args.record)
    if args.geometry:
        api["geom"](opt, HERE)
    raw = rows(HERE / "g9-16-k4-r.txt.gz")
    record = json.loads((HERE / "g9-16-k4-r.json").read_bytes())["checked"]
    group, = record["groups"]
    assert group["boards"] == [[9, 16, 28, 4, 9, 2, 0, 64]]
    assert group["seeds"] == [[16,4,4],[28,9,95]]
    data = gzip.decompress((HERE / "g9-16-k4-r.txt.gz").read_bytes())
    assert hashlib.sha256(data).hexdigest() == record["sha"] and len(raw) == record["classes"]
    # Prior coverage only matters for allocating a class to this new chart.
    prior = {}
    for rel in ["g9-16.txt.gz", "distant/g9-16.txt.gz"]:
        for word in rows(OLD / rel):
            prior[api["sig"](word)] = rel
    census = {}
    fresh_rows = []
    surviving = []
    for i, word in enumerate(raw):
        weight = parity(word)
        if physical(word) & {14, 20, 22}:
            status = "earlier-split"
        else:
            status = prior.get(api["sig"](word), "new-to-comparison")
        counts = census.setdefault(status, [0]*9)
        counts[weight] += 1
        if status == "new-to-comparison":
            surviving.append(i)
        if status == "new-to-comparison" and weight in (1, 7):
            fresh_rows.append(i)
    report = dict(total=len(raw), weight_by_status=census, raw_sha=record["sha"],
                  all_new_ids=surviving, A_parity_ids_among_new=fresh_rows, zero_based=True)
    write_or_compare("counts.json", report)
    print("counts", {k: (sum(v),v[1]+v[7]) for k,v in census.items()}, "CPU",round(cpu(),3),
          "wall",round(time.monotonic()-start,3), "peak_KiB",
          max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss), flush=True)


if __name__ == "__main__":
    main()
