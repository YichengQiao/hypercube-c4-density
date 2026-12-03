"""Reproduce the compact Lean inputs from the original stage-67 price table and physical witness."""
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
prices = json.loads(gzip.decompress((here.parent / "keep-prices.json.gz").read_bytes()))
upstream = here.parents[2] / "phase64/layers/control.edges"
raw = upstream.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "971ef59ed01404e435c44c0b47cf110f7ba0742dbcac94f9538b1c20615fa0b9"
seed = 0
for line in raw.splitlines():
    x, y = map(int, line.split())
    axis = (x ^ y).bit_length() - 1
    assert x < y and y - x == 1 << axis and not x & (1 << axis)
    seed |= 1 << (8*x + axis)
assert seed.bit_count() == 682
faces = [(span << 8) + base for span in range(256) if 2 <= span.bit_count() <= 7
         for base in range(256) if not base & span]
assert [tuple(row["closed"]) for row in prices] == list(itertools.combinations(range(8), 2))
lines = []
for row in prices:
    u, v = row["closed"]
    values = [u, v, row["numerator"]] + [(w << 16) + faces[i] for i, w in row["price"]]
    lines.append(" ".join(map(str, values)))
for name, data in [("prices.txt", "\n".join(lines) + "\n"), ("seed.txt", str(seed) + "\n")]:
    path = here / name
    if args.write:
        path.write_bytes(data.encode("ascii"))
    assert path.read_bytes() == data.encode("ascii")
    print(name, len(data), hashlib.sha256(path.read_bytes()).hexdigest())
