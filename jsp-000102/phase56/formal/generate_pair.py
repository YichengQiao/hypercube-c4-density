"""Transcribe a labelled Q8 witness and compute a matching in its two common Q7 layers."""
import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent

def render():
    source = HERE.parent / "layers-a/pool-299-0.edges"
    edges = [tuple(map(int, line.split())) for line in source.read_text().splitlines()]
    assert len(edges) == len(set(edges)) == 682
    rows = [[] for _ in range(256)]
    for x, y in edges:
        assert 0 <= x < y < 256 and (x ^ y).bit_count() == 1
        rows[x].append(y)
        rows[y].append(x)
    lower = {(x, y) for x, y in edges if y < 128}
    upper = {(x - 128, y - 128) for x, y in edges if x >= 128}
    assert len(lower) == len(upper) == 299
    adjacency = {}
    for x, y in sorted(lower & upper):
        left, right = (x, y) if x.bit_count() % 2 == 0 else (y, x)
        adjacency.setdefault(left, []).append(right)
    mates = {}
    def augment(left, seen):
        for right in adjacency[left]:
            if right in seen:
                continue
            seen.add(right)
            if right not in mates or augment(mates[right], seen):
                mates[right] = left
                return True
        return False
    for left in sorted(adjacency):
        augment(left, set())
    assert len(mates) == 44
    table = ",\n".join("  [" + ",".join(map(str, sorted(row))) + "]" for row in rows)
    pairs = ",\n".join(f"  ({x},{y})" for y, x in sorted(mates.items()))
    return ("import LayerSlice\n\nnamespace Q8FixedPair\nopen Q8Certificate Q8Slices\n"
            "def rowTable : List (List Vertex) := [\n"+table+"]\n"
            "def matching : List (Pos × Pos) := [\n"+pairs+"]\nend Q8FixedPair\n")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    dest = HERE / "PairData.lean"
    data = render().encode()
    if args.write:
        dest.write_bytes(data)
    elif dest.read_bytes() != data:
        raise SystemExit("Lean transcription differs from the physical witness")
    print("Verified 682 edges, two 299-edge facets, and a 44-edge common matching.")
