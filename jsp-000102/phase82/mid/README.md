# Distance at most 15 for 55 defects and at least five per direction

A defective square has even edge occupancy. Distance is the minimum number of edge toggles that makes every square odd. Let $v$ be the smallest, over the eight axes, of the numbers of defective squares using that axis.

**Result.** If an eight-cube graph with 55 defects has $v\ge11$, its distance is at most 15. If it is square-free with at least 683 edges and $v\ge5$, its distance is also at most 15. Neither statement requires a directional edge profile or a lower bound on the distance. This is a native finite result.

## What is covered

The [radius computation](../radius/README.md) gives the definitions, slice construction, word generation and degree accounting. Use its seven-cube bounds and seed generators, with target distance at least 17. All possible $v$ are odd and at most 13. The three enclosed tables carry the following results.

| $v$ | Necessary parameter rows | 17-edge charts | 19-edge charts | New square sets up to isometry | Degree search nodes |
|---|---:|---:|---:|---:|---:|
| 5 | 52 | 16,821 | 96 | 12,730 | 36,647,826 |
| 7 | 52 | 8,880 | 0 | 4,258 | 3,026,113 |
| 9 | 37 | 3,789 | 0 | 1,795 | 2,163,163 |
| 11 | 43 | 0 | 0 | 0 | 0 |
| 13 | 38 | 0 | 0 | 0 | 0 |

The 96 words with 19 edits have precisely the defect patterns of previously excluded radius representatives up to isometry. Every one of the 18,783 new classes fails the square-free 683-edge condition. The $v=11,13$ exclusions are purely geometric. The numbers of representatives are cover sizes. They do not certify that any listed word is shortest.

The optional comparison with $v=3$ is included in the default geometry replay. It gives 43 rows, 7,201 words of length 17, 113 words of length 19 (all matched to the radius list) and 5,009 new classes. This module leaves the density checks for those classes to the separate computation in `../high/`. It does not consider $v=1$.

## Changes to the geometric argument

* In `seeds.py` the allowed horizontal length is raised to 15. Both empty seed tests used by the earlier bounds run again.
* In `mid.py` the assumed distance is 17. For $v=13$, the guaranteed lower overlap with the upper copy $H$ is only two. The two-anchor version considers the first two common edges. For smaller $v$ the first three still suffice. When the lower length $k$ equals $(17-v)/2$, the inequalities $17-k\le |H|\le k+v$ force equality and $A\subset H$. For some such rows `subset.inc` tests every $k$-subset of $H$, allowing even nonminimal lower repairs. The actual lower and directional defect counts and explicit cut tests still apply.
* The only possible shores of size six have at least six induced edges. A disconnected six-vertex cube subset has at most five edges by summing the size-specific bounds over its components. In the connected case there is a cycle. Every axis occurs an even number of times on a cycle. A spanning tree containing all but one edge of that cycle therefore repeats at least one axis. Its five edges use at most four axes, so the entire shore lies in a four-cube. Trying all six-subsets of that cube through the origin covers them up to translation and coordinate permutations.
* `key.cpp` reconstructs all 55 defective squares by XOR. Translate a corner of maximum incidence to zero. For each axis build its histogram indexed by square base weight and axis status (free, fixed zero, fixed one). Sort the axes by these invariant histograms, try all ties, and minimize the **complete sorted list** of transformed square bases and free-axis masks over all eligible origins. Equality of keys implies a cube isometry. The keys are also invariant under every such isometry. The short integer index in `mid.gz` gives the first equal key in the sorted input including the radius representatives first. Chart digests in the ledger supplement the recomputation.

## Complete score tests

`price.py` and `pext.inc` adapt the radius worker to the 17-edit representatives. The governing identity is
$$
F+Z-O=3|G|-2048+\sum_x (d_x-5)(d_x-6)/2.
$$
Here $F,Z,O$ count full, empty and opposite-only squares. Any admissible graph therefore has an empty-minus-opposite score less the degree charges of at least 1. Each complete spin assignment describes a graph with the prescribed square parities. It suffices to rule out this threshold even when the degree charges are relaxed by minimizing over unobserved spokes at each vertex.

The initial score for a full square is now $-56$, more than enough to offset the other 54 squares. The absolute value of every sum of disjoint score terms, including maximized messages, is at most $55\cdot56+256\cdot15$, since the maximum degree charge is 15. Twice this upper bound fits in a signed 16-bit integer. The processor's bit-extraction operation projects onto sorted factor variables. Simultaneous spin complementation leaves every initial factor invariant, hence also every conditional maximization. This allows filling the second half of a joint table by reversing its first half. The final search uses the same telescoping losses and monotone additional degree charges as the radius calculation.

Plan choices affect only work and the initial subsets of priced incident spokes. Some choices omit initial spokes at a deterministic subset of centers. Every charge is still a lower bound on the corresponding physical degree charge. The recorded plans all completed with zero accepted leaves before their node limits. Each row of `plans.gz` holds the node cap, width cap, plan style, traversal option and unused rotation (zero), followed by the eight output integers of the radius worker. The largest actual width was 23 and the largest search used 536,905 nodes. No deletion-role pruning, star exchange or earlier density threshold is needed.

## Replay

Use Linux or WSL, Python 3.10+, GCC C++20 and an x86 processor with BMI2 and POPCNT. Keep all the files in `../radius/release.txt` in the adjacent radius directory. Leave CUBE48_EMIT_PLAN unset. Run the two commands in order.

~~~sh
python3 -B ../radius/replay.py
python3 -B replay.py
~~~

The first checks the reused radius classes. The second compiles from source in a temporary directory, regenerates and compares the geometric ledgers, then checks each successful plan, including exact completion status. To repeat only one half of the second command, pass `--geometry` or `--prices`. See `cold.txt` for actual resource use of the second command. There is no Lean check or independent proof-system validation of these programs.
