# Three independent vertical positions in the (8,3) normalization

For the 16+28 split, use lower and upper minimum facet repairs A and B of sizes four and eight. The shore is a three-vertex set S. For three independent positions the seven-cube boundary C has size 21, and the crossing syndrome A △ B △ C has size nine. Equality in 21 ≤ 4+8+9 forces A and B to be disjoint subsets of C. This physical implication is proved in Lean as [Triad59.independent_cover](../formal/Triad59.lean).

A minimum upper repair has degree at most three, since toggling the seven incident edges at a vertex preserves its face syndrome. The three star sizes therefore sort to (3,3,2). Counting 48 incidences in exactly 28 odd squares forces ten cancellations, where a face with t incidences contributes floor(t/2). At most seven can be attributed to pairs at the same center. For two distinct nonadjacent centers a common face exists only at distance two, in which case it is unique. The surplus over within-center pairs is at most one per such center pair, including when a face contains four switches. Thus all three distances must equal two.

For three unordered cube vertices, the three sorted distances determine their isometry class. Once one vertex is translated to zero, the other supports' sizes and their common intersection determine all four column multiplicities. Vertex permutations implement every permutation of the three pairwise distances. The direct program visits all normalized distance triples and retains every possible minimum upper support, even when its minimum property was not independently established. It then chooses four of the thirteen remaining incident edges on the lower facet. This extra coverage is safe.

| Stage | Count |
|---|---:|
| Independent triple isometry classes | 17 |
| Upper candidates checked on each shore | 77,175 |
| Upper candidates with 28 defects, all at distances (2,2,2) | 1,500 |
| Upper/lower placements with 16 lower defects | 36,816 |
| Placements with the required directional parity | 6,912 |
| Distinct 53-face syndromes after cube isometries | 67 |
| Native DRAT refutations / open among the 67 | 67 / 0 |

The physical CNFs implement the two square-counting inequalities documented in the [adjacent decision proof](../decision/SCOPE.md). The 67 rows, CNF hashes, exact refutations and a solver-independent C replay are provided. None of these syndromes occurs in the two-point union. A separate census grows 1,329 normalized upper candidates and visits every one of their 341,376 unordered vertex triples. It retains overlap candidates on seven of the 23 shore orbits, the six containing adjacent pairs and the independent (2,2,2). The seed generator is the project's earlier seven-cube program. The independent-shore exclusion uses the direct star enumeration and needs no upper seed catalogue.

From this directory run the following. The physical C verifier is bundled in the repository. The geometry and SAT proof replay are native; the three-star implication has a separate Lean kernel proof.

```sh
python3 -B independent_shore.py
python3 -B compare.py
python3 -B decide.py
python3 -B audit.py
python3 -B replay.py
```

The direct independent-shore enumeration took 4.359 CPU seconds, the full-distance comparison 5.484, the 67 proof discoveries 29.500 and the independent DRAT replay 18.423. The compressed proof file has 13,262,581 bytes. The separate upper-seed census took 10.672 CPU seconds with 167,132 KiB peak RSS. [Decisions and hashes](independent-decisions.json) · [Direct geometry census](independent-shore.json) · [Upper-seed census](census.json)

