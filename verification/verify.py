"""Audit an integer endpoint edge list in Q_n. Exit 0 on success, 1 on rejection."""

import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys


def edge_key(u, v):
    return (u, v) if u < v else (v, u)


def audit(data, n, expected_edges=None):
    if type(n) is not int or n < 2:
        raise ValueError("dimension must be an integer >= 2")
    if isinstance(data, dict):
        if "n" in data and (type(data["n"]) is not int or data["n"] != n):
            raise ValueError("declared dimension differs from the requested dimension")
        raw = data.get("edges")
    else:
        raw = data
    if not isinstance(raw, list):
        raise ValueError("expected a JSON array of edges")
    nv = 1 << n
    edges = set()
    neighbors = [set() for _ in range(nv)]
    direction_counts = [0] * n
    for i, pair in enumerate(raw):
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"edge {i} must have two endpoints")
        u, v = pair
        if any(type(x) is not int or x < 0 or x >= nv for x in pair):
            raise ValueError(f"edge {i} has invalid endpoints {pair!r}")
        mask = u ^ v
        if mask.bit_count() != 1:
            raise ValueError(f"edge {i} is not a single-bit change: {pair!r}")
        key = edge_key(u, v)
        if key in edges:
            raise ValueError(f"duplicate undirected edge {key!r}")
        edges.add(key)
        neighbors[u].add(v)
        neighbors[v].add(u)
        direction_counts[mask.bit_length() - 1] += 1

    histogram = [0] * 5
    first_cycle = None
    for i, j in combinations(range(n), 2):
        bi, bj = 1 << i, 1 << j
        for base in range(nv):
            if base & (bi | bj):
                continue
            left, right, top = base | bi, base | bj, base | bi | bj
            boundary = [(base, left), (base, right), (left, top), (right, top)]
            occupied = sum(e in edges for e in boundary)
            histogram[occupied] += 1
            if occupied == 4 and first_cycle is None:
                first_cycle = [base, left, top, right]

    # Pure graph check: choose opposite vertices and two common neighbors.
    doubled_cycles = sum(comb(len(a & b), 2) for a, b in combinations(neighbors, 2))
    if doubled_cycles != 2 * histogram[4]:
        raise RuntimeError("coordinate and adjacency cycle counts disagree")
    if sum(histogram) != comb(n, 2) * (nv // 4):
        raise RuntimeError("face coverage mismatch")
    if sum(k * count for k, count in enumerate(histogram)) != (n - 1) * len(edges):
        raise RuntimeError("edge-face incidence count mismatch")

    errors = []
    if expected_edges is not None and len(edges) != expected_edges:
        errors.append(f"expected {expected_edges} edges, found {len(edges)}")
    if isinstance(data, dict) and "num_edges" in data:
        if type(data["num_edges"]) is not int or data["num_edges"] != len(edges):
            errors.append("declared num_edges differs from the edge list")
    if histogram[4]:
        errors.append(f"found {histogram[4]} four-cycles")
    return {
        "accepted": not errors,
        "errors": errors,
        "dimension": n,
        "ambient_vertices": nv,
        "vertices_incident": sum(bool(v) for v in neighbors),
        "ambient_edges": n * nv // 2,
        "distinct_unit_edges": len(edges),
        "direction_counts_lsb_first": direction_counts,
        "degree_histogram": dict(sorted(Counter(map(len, neighbors)).items())),
        "coordinate_faces_checked": sum(histogram),
        "face_histogram_0_through_4": histogram,
        "four_cycles_via_common_neighbors": doubled_cycles // 2,
        "first_four_cycle": first_cycle,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--dimension", type=int, default=8)
    parser.add_argument("--edges", type=int, help="require this exact edge count")
    args = parser.parse_args()
    try:
        raw = args.path.read_bytes()
        report = audit(json.loads(raw), args.dimension, args.edges)
        report["sha256"] = hashlib.sha256(raw).hexdigest()
    except (OSError, ValueError) as exc:
        report = {"accepted": False, "errors": [str(exc)]}
    print(json.dumps(report, indent=2))
    return 0 if report["accepted"] else 1


if __name__ == "__main__":
    sys.exit(main())
