"""A rooted oriented edge with two ordered transverse directions on a 3-cube."""
from collections import Counter
from gram_features import cube_orbits


def edge_pairs():
    index = {(x, i): j for j, (x, i) in enumerate(
        (x, i) for i in range(3) for x in range(8) if x & (1 << i) == 0)}
    rows = []
    for h, images in cube_orbits():
        row = Counter()
        for m in images:
            def bit(x, i):
                return (m >> index[x, i]) & 1
            def pattern(j):
                return bit(0, j) + 2 * bit(1, j) + 4 * bit(1 << j, 0)
            b, a, c = bit(0, 0), pattern(1), pattern(2)
            assert not b or max(a, c) < 7
            row[b, a, c] += 1
        assert sum(row.values()) == 48
        assert all(row[b, c, a] == v for (b, a, c), v in row.items())
        rows.append((h, row))
    return rows
