# Four holes in a quarter of a thirteen-hole facet

In a square-free eight-cube of profile $(88,85,85,85,85,85,85,85)$, cut along a light axis $i$. Suppose the facet on one side has 51 heavy edges. If a second light axis $j$ divides the 13 absent heavy sites into four and nine, the first facet must have **at least 38 edges along $j$**. The argument does not assume $j$ has minimum size. It does not settle the 5+8 or 6+7 splits.

## Physical reduction

The six ordinary columns have total at least 246, since the opposite two six-cubes each have at most 132. Split the near side along $j$. Its five remaining columns have total at most $100+109=209$ by the [prism bounds](../../phase69/quarter/). Thus $j$ has at least 37 edges. Equality requires exactly 100 and 109 edges in the two five-column sums, and the two far sheets each have 132.

On the four-hole side, the two copies of every one of the 80 horizontal slots contribute at most one edge plus a bonus if the slot touches a hole. Attaining 100 requires 20 distinct bonus slots, each doubled, and 60 singly occupied slots. Holes must be pairwise nonadjacent. Distance two is also impossible, since every slot of the square spanned by those holes would then be doubled. [low.py](low.py) checks that all 120 such codes are isometric to $\{0,15,22,25\}$. The [previous binary coloring census](../../phase68/cuts/isolated/README.md) gives 209 representatives under the stabilizer and simultaneous exchange of the heavy sheets. Exchange means reflecting the heavy coordinate of the entire cube. We check every square of all 209 actual prisms. Each has 20 edges per horizontal direction.

The nine-hole side has $109+23=132$ edges. For each fixed low prism we retain **all** labelled 132-edge graphs with 23 in the heavy direction. No stabilizer of the high prism is used to reduce relative placement. The three possible high spectra give the following near spectra, including the 37. The paired prisms must admit 37 joining sites on their common six-cube graph.

| Case | Near spectrum | Tested prism pairs | Admitting 37 links | Rows in first pairing check |
|---|---|---:|---:|---:|
| 0 | 37 41 41 41 41 45 | 6,420,480 | 40,783 | 44,823 exact |
| 1 | 37 41 41 41 43 43 | 149,276,160 | 868,385 | 868,385 partial |
| 2 | 37 41 41 42 42 43 | 12,840,960 | 33,728 | 38,083 exact |

For an independent set of required size $b$ on a residual graph with $n$ vertices, a matching with $r$ edges gives $b\le n-r$. Equality forces **every unmatched vertex** into the set. Include those vertices and discard their neighbors. For an exact search, branch on a remaining vertex and its exclusion, pruning only when the matching makes a completion impossible. For a partial row stop before this binary branching. Every corresponding exact graph contains the emitted edges. All such rows retain the target quota 37 even if fewer links have been fixed.

This selection takes place in the $j$ direction. The subsequent matching check is along $i$. It uses the [paired far-sheet engines](../near246/README.md), which enumerate all labelled far graphs of complementary quota. A matching found on a partial near row stays a matching in any completion. If the two matching sizes $a,b$ exceed 43 in sum, they disallow 85 links along $i$. If the common far graph has matching size above 27, it disallows 37 far heavy sites. Otherwise let $W$ consist of near heavy sites exposed by both first matchings. Each forces an omitted site among the two $i$ links and the far heavy edge. If the common far graph outside $W$ has a matching of size $r$, there are at least $a+b+|W|+r$ distinct omissions. The three sets of 64 sites allow only $192-85-37=70$ omissions.

## Full checks

| Stream | Tested rows | Pairs fitting 85 | Also fitting 37 | Still unresolved |
|---|---:|---:|---:|---:|
| [0](joined0.json) | 44,823 | 217,472 | 1,967 | 0 |
| 1, partial | 868,385 | 138,565,430 | 364,823 | 141 or 169 |
| [2](joined2.json) | 38,083 | 1,436 | 16 | 0 |
| [3](joined3.json), exact refinement of 116 partial rows | 90,146 | 1,364,641 | 47,443 | 0 |
| [4](joined4.json), exact refinement of 38 more partial rows | 26,254 | 698,644 | 12,657 | 0 |

These numbers include repetitions across rows. [Primary](large0.json) and [secondary](large1.json) agree on the first two counts row by row. Their different matching orders leave 141 pairs on 116 rows and 169 on 138 rows, respectively. We take the union of these row sets. [tight.cpp](tight.cpp) reconstructs both original prisms from each partial row and searches afresh for **every** choice of 37 links. Both engines exclude every exact row in the two refinement streams. This gives two complete matching checks sharing the prism inputs and near-link generation.

[Small73.fourForces38](Small73.lean) states the result for physical graphs, assuming the inherited prism bounds and the explicit external predicate Small73.packingInput. This predicate only specifies the two saturated prisms, their 37 links and the opposite ordinary sheets, with no assumed far heavy or main joining sites. The Lean proof transports the counts, forces equality and applies [Packing73](../Packing73.lean). Its reported axioms are propext, Classical.choice, Lean.ofReduceBool and Quot.sound. The enumerations establishing packingInput are native computations outside Lean.

## Reproduction

From this directory use Python 3.11+ on Linux with GCC/G++ and the preceding sources.

~~~sh
python3 -B replay.py
python3 -B replay.py --full --ptx /directory/with/pass-and-other-ptx
lean -j1 Small73.lean
~~~

The first command checks the 120 codes, 209 physical prisms and ledgers. The second regenerates every stream in an empty temporary directory. It needs the [phase-72 CUDA setup](../../phase72/bulk/README.md) and the compiled kernels named pass.ptx and other.ptx. Omitting the PTX option selects CPU scanning, which can take hours. The Lean command requires the compiled imports of Columns73 on LEAN_PATH. The complete native checks were executed in separate steps using local GPU filtering. The combined full driver has not been timed separately.

Case 1 generation took 31.68 CPU seconds. The primary run reached its time limit at a completed boundary of 825,200 rows after 154.96 CPU seconds. We resumed on the remaining 43,185 rows, taking 6.15 CPU seconds in the scan loop, and renumbered those rows consecutively. The receipt validates all 868,385 row indices. The complete secondary run took 238.14 CPU seconds including aggregation. Cases 0 and 2 took 5.15 CPU seconds together to generate with precompiled code and 10.20 CPU seconds for dual pairing. Dual pairing of the two refinements took 15.84 and 19.70 CPU seconds. These times exclude development tests. No peak GPU memory was measured.
