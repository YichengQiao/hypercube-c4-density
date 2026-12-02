"""A facet indicator must contain both strict transitions along one common axis."""
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "phase56" / "decision-a" / "type-a.cnf.gz"
BASE_SHA = "ecbeb0211d8b04ef770885dd832bc74c6c45c8b23a975bba771c2c88403ce9f4"


def edges(n):
    return [(x, x | 1 << i) for x in range(1 << n) for i in range(n) if not x >> i & 1]


def suffix(n, top, axes):
    edge_id = {edge: j for j, edge in enumerate(edges(n), 1)}
    rows = []
    for i in axes:
        others = [j for j in range(n) if j != i]
        d = len(others)
        chosen = list(range(top + 1, top + 1 + d))
        top += d
        addresses = [list(range(top + d*k + 1, top + d*(k+1) + 1)) for k in range(4)]
        top += 4*d
        rows.append(tuple(chosen))
        rows.extend((-a, -b) for a, b in itertools.combinations(chosen, 2))
        for k, select in enumerate(chosen):
            for pair in (0, 2):
                lo, hi = addresses[pair][k], addresses[pair+1][k]
                rows.extend([(-select, -lo), (-select, hi), (select, -lo, hi), (select, lo, -hi)])
        for address, required in zip(addresses, (False, True, True, False)):
            for x in range(1 << n):
                if x >> i & 1:
                    continue
                excluded = tuple(-v if x >> j & 1 else v for j,v in zip(others,address))
                e = edge_id[x, x | 1 << i]
                rows.append(excluded + (e if required else -e,))
    return top, rows


def render(rows):
    return b"".join((" ".join(map(str,r)) + " 0\n").encode("ascii") for r in rows)


def make():
    parent = gzip.decompress(BASE.read_bytes())
    digest = lambda b: hashlib.sha256(b).hexdigest()
    assert digest(parent) == BASE_SHA
    head, body = parent.split(b"\n", 1)
    assert head == b"p cnf 3056 17664" and body.count(b"\n") == 17664
    top, extra = suffix(8, 3056, range(8))
    new = render(extra)
    assert len(set(extra)) == len(extra)
    assert all(len(set(row)) == len(row) and not set(row).intersection(-k for k in row) for row in extra)
    raw = f"p cnf {top} {17664+len(extra)}\n".encode("ascii") + body + new
    facts = dict(profile=[88]+[85]*7, physical_variables=1024, parent_sha256=digest(parent),
                 original_variables=3056, original_clauses=17664, auxiliary_variables=top-3056,
                 additional_clauses=len(extra), variables=top, clauses=17664+len(extra),
                 suffix_sha256=digest(new), dimacs_sha256=digest(raw), dimacs_bytes=len(raw))
    return raw, facts


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    raw, facts = make()
    if args.emit:
        args.emit.write_bytes(raw)
    receipt = HERE / "model.json"
    packed = HERE / "type-a-nonunate.cnf.gz"
    if args.record:
        receipt.write_text(json.dumps(facts, indent=2) + "\n")
        packed.write_bytes(gzip.compress(raw, compresslevel=9, mtime=0))
    else:
        assert json.loads(receipt.read_bytes()) == facts and gzip.decompress(packed.read_bytes()) == raw
    print(json.dumps(facts))
