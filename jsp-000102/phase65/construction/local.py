"""Project all two-shore Q3 constraints to unsigned occupancy edits.

A requirement on a formerly empty slot makes it a single, a requirement on
a double makes it remain double. With no requirement these can optimally
be made empty and single, respectively. Infeasibility is monotone in the
set of requirements. Each minimal infeasible set yields one clause.
"""
from itertools import combinations
from board import ED, idx, source

def local_clauses():
    _, _, role = source()
    cube = [(x, x | (1 << d)) for d in range(3) for x in range(8) if not x >> d & 1]
    cube_index = {e: i for i, e in enumerate(cube)}
    squares = []
    for i, j in combinations(range(3), 2):
        for x in range(8):
            a, b = 1 << i, 1 << j
            if x & (a | b): continue
            squares.append(sum(1 << cube_index[e] for e in [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)]))
    # A color word marks which single slots are used on the lower shore.
    mixed = {s: sum(1 << w for w in range(4096) if 0 < w & s < s)
             for q in squares for s in range(4096) if s & ~q == 0}
    clauses = set()
    for axes in combinations(range(7), 3):
        axmask = sum(1 << d for d in axes)
        image = [sum(1 << axes[d] for d in range(3) if x >> d & 1) for x in range(8)]
        for base in range(128):
            if base & axmask: continue
            edges = [idx[base+x, base+y] for x,y in [(image[v],image[w]) for v,w in cube]]
            empty = sum(1 << j for j,e in enumerate(edges) if role[e] == 0)
            double = sum(1 << j for j,e in enumerate(edges) if role[e] == 2)
            variable = empty | double
            good = set()
            for nreq in range(1 + variable.bit_count()):
                for positions in combinations([j for j in range(12) if variable >> j & 1], nreq):
                    req = sum(1 << j for j in positions)
                    if any((req ^ (1 << j)) not in good for j in positions): continue
                    absent = empty & ~req
                    forced_double = double & req
                    candidates = (1 << 4096) - 1
                    for q in squares:
                        if not q & absent: candidates &= mixed[q & ~forced_double]
                    if candidates:
                        good.add(req)
                    else:
                        clauses.add(tuple(sorted(-(edges[j]+1) if empty >> j & 1 else edges[j]+1 for j in positions)))
    return sorted(clauses)
