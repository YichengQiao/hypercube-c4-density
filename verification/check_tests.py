"""Deterministic regression, rejection and small-cube tests for verify.py."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from verify import audit


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def tests():
    out = {}
    for n, expected in [(2, 3), (3, 9)]:
        vertices = range(1 << n)
        cube = [[u, v] for u, v in combinations(vertices, 2) if (u ^ v).bit_count() == 1]
        accepted = Counter()
        for bits in range(1 << len(cube)):
            edges = [e for i, e in enumerate(cube) if (1 << i) & bits]
            report = audit(edges, n)
            if report["accepted"]:
                accepted[len(edges)] += 1
        check(max(accepted) == expected, "wrong low-dimensional maximum")
        out[f"Q{n}"] = {"graphs_checked": 1 << len(cube), "maximum": max(accepted),
                        "number_attaining_maximum": accepted[expected]}

    for pair in [[0, 1], [1, 0], [0, 0], [2, 4], [-1, 0], [0, 256], [False, 2], [3]]:
        try:
            audit([[0, 1], pair], 8)
        except ValueError:
            continue
        raise AssertionError(f"malformed or repeated edge passed: {pair}")
    out["malformed_input_rejections"] = 8

    path = Path(__file__).with_name("q8_odd_square_682.json")
    data = json.loads(path.read_bytes())
    plus_one = data["edges"] + [[0, 8]]
    bad = audit(plus_one, 8, 683)
    check(not bad["accepted"] and bad["first_four_cycle"] is not None, "accepted square")
    out["old_witness_plus_0_8"] = bad
    check(not audit(data, 8, 683)["accepted"], "ignored target edge count")
    return out


if __name__ == "__main__":
    print(json.dumps(tests(), indent=2))
