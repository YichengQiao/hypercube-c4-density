# Simultaneous changes to the connectors and the opposite seven-cube

Fix any of the 131 nonoriginal, 299-edge facets in the two lists included here. Let R be the original 84 crossing positions of the square-free 682-edge control. **If 85 crossing edges are present and at least 83 of their positions belong to R, any square-free gluing has at most 682 edges.** Every edge of the opposite Q7 is free. The bound applies to every horizontal direction profile. It covers 10,415,548 labelled choices of fixed layer and crossing set.

A second exact result allows **all** 85-position crossing sets. Choose the two facets independently from the two included lists, in their displayed coordinates, with at least one nonoriginal choice. Allow arbitrary horizontal edges of either chosen graph to be deleted. The exact maximum is **680 edges** over all 4,001 pairs. The explicit [winning edge list](winner.edges) has layers of sizes 296 and 299. Its crossing set contains all 84 original positions. The physical histogram for 0 to 4 occupied edges in a square is (1,299,15,1477,0). Its direction counts are (84,87,85,84,86,85,84,85).

## Fixed-layer coverage

The two lists contain 46 and 87 square-free graphs. For each list, index zero is the reference facet. The fixed-layer statements use the other 45 + 86 entries. Stage 57 previously certified pairwise inequivalence of the 133 graphs, and checked that 129 of the 131 nonoriginal ones are outside the historical 11,115-type pool. The local replay here checks all 672 squares in each listed facet. The historical inequivalence and old-pool comparison use the earlier proof. [Stage 57 layer construction](../../phase57/layers/README.md)

The following rows are disjoint. The right column counts fixed facet types for which **every** crossing set in the middle column has been excluded at total size 683.

| Old crossing positions removed | Labelled 85-position crossing sets per fixed layer | Fixed layers fully excluded |
|---|---:|---:|
| 0 | 44 | 131 of 131 |
| 1 | 84 × C(44,2) = 79,464 | 131 of 131 |
| 2 | C(84,2) × C(44,3) = 46,168,584 | 64 of 131 |

The last row adds 2,954,789,376 labelled cases. The bounds apply in the supplied coordinates and after simultaneous isometry of the fixed layer and the reference set. Independently relocating the reference set relative to that layer can change the answer. The other 67 types at two removals, and more general choices of layers and crossing positions, remain outside this full-coverage result.

## A rational inequality that works for many crossing sets

For a fixed square-free seven-dimensional layer L and crossing set C, an edge xy of L with x,y in C must be absent from the opposite layer F. Let y(q) be any nonnegative integer weights on the 672 squares of Q7, and set B=65,536. Define r(e) as the positive part of B minus the sum of weights on the squares incident with e. Since each square contains at most three edges of F, summing the pointwise bound B ≤ r(e) + sum of incident weights over e in F gives

~~~text
B |F| ≤ 3 sum_q y(q) + sum_{e not in L[C]} r(e).
~~~

The reader can therefore verify a certificate by integer arithmetic even when the linear solver used to discover y returns fractional values. Different crossing sets can use different weight vectors. Across the 131 fixed layers, 351 vectors suffice. The independent C++ checker takes the smallest valid bound separately for each of the 79,508 crossing sets in the first two rows. For the third row it visits all 3,486 pairs of removed positions and sums the three smallest weighted costs from still-retained old vertices to possible new vertices. Edges between the three new positions have nonnegative cost and can be dropped from this lower estimate on the forced omissions. This calculation incurs no restriction on F.

The first set of 131 vectors proved the single-removal bound for 126 types. Further vectors closed the five cases (0,15), (1,28), (1,29), (1,30) and (1,84). The two final lists of 893 and 108 pending crossing sets both became empty. [Initial prices](prices.json.gz) · [Refinement](refinement.json.gz) · [Final two types](tail.json.gz)

## All choices of 85 connectors for two aligned facets

For reference facets L and U, an admissible connector set is independent in their common graph L intersect U after horizontal deletions. If a matching of size 44 remains, the 43 vertices outside 85 connectors cannot cover it. Starting from 299 + 299 + 85 edges, retaining at least 681 allows at most two horizontal deletions.

The common graph has matching number 44 for four of the 4,001 pairs, and 45 for three. Every other pair has at least 46 disjoint common edges. Removing two edges in layers can destroy at most two edges of one such matching. For each of the seven remaining pairs the independent checker tries **every** pair of distinct common edges, totalling 131,830 two-edge deletions. Every reduced graph still has a 44-edge matching. This also covers fewer than two common deletions by monotonicity. Deleting different copies of the same edge or deleting a noncommon edge destroys fewer common edges. The [680-edge graph](winner.edges) gives equality. [One-deletion search](unrestricted.json) · [Two-deletion search](two-delete.json)

The 4,001-pair theorem covers arbitrary crossing positions and relative deletions in the displayed coordinates. It does not enumerate independently rotated or translated copies of the two facets. The fixed-layer theorem above permits new opposite edges anywhere.

## Reproduction and controls

From this directory on Linux or WSL, with Python 3.10+ and a C++20 compiler, run 

~~~sh
python3 -B replay.py
~~~

This command is read-only. It compiles [the independent integer checker](check.cpp) in a temporary directory, verifies the price certificates and physical matching bounds, and enumerates all 1,792 physical Q8 squares of the output and both controls. Removing (39,167) from the bundled [683-edge one-square input](source/one-square.edges) gives the old 682-edge square-free positive control. The only other upstream inputs are the two public, project-generated edit lists [facet-0.json](source/facet-0.json) and [facet-1.json](source/facet-1.json). All three are hash-locked. The [cold receipt](cold.json) records a successful replay from an isolated tree containing only the eleven listed files, with 1.139 CPU seconds, 1.809 wall seconds and 120,796 KiB peak RSS. It uses no optimization library and no earlier phase directory.

The three main price-generation runs used 9.701, 4.017 and 1.750 CPU seconds. The optional restricted-physical, matching and trial searches used a further 3.331 CPU seconds in their frozen runs. A six-facet pilot used 1.249 CPU seconds. The research and checking runs, including the final cold replay and preliminary checks, stayed within the 40-CPU-second allowance. To regenerate numerical prices, use a writable copy with NumPy and SciPy's HiGHS backend and run these commands. Timed integer searches can produce different feasible incumbents; the archived certificate check uses only the bundled integer data and physical edge lists.

~~~sh
python3 -B price.py --all
python3 -B finish.py
python3 -B tail.py
python3 -B probe.py
~~~

The best physical output of these new neighborhoods has 680 edges. The known unrestricted lower bound is 682. This test supplies neither a 683-edge construction nor a global upper bound of 682.
