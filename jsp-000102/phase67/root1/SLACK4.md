# A physical cut at minimum slack four

This tranche eliminates orbit **536452** (one labelled mask, hexadecimal `a04812a002248110`) from the eighteen proper-span root-1 orbits of minimum slack four. It is an exhaustive **native physical reduction**. The inputs are the earlier certified fixed 302-edge facet and its exceptional far-hole ledger. The sixteen-slot cell maxima, shared join projections, equality cases, and the ensuing necessary physical search are recomputed from the geometry. There is no DRAT or Lean theorem for this orbit. The earlier 141 zero-slack refutations have their own replay. [Closed row and updated frontier](after4.json) · [Exact open masks](remaining-after4.txt.gz)

## Joining patterns on the physical cells

A cell contains two three-dimensional light subcubes at either end of the distinguished heavy direction. Fix all sixteen join bits, with the two 8-bit halves denoted by L and R. A near heavy edge, a present far heavy edge, and both corresponding joins cannot coexist. For each horizontal half the allowed far edges exclude exactly those near edges having both their ends in its chosen joins. Write the resulting two 12-bit allowed sets as A and B. If T is the set of transverse edges whose two far heavy endpoint edges are present, the two selected horizontal sets X and Y must satisfy `X ∩ Y ∩ T = ∅`; each horizontal set must also be square-free on its three-cube. Thus the exact maximum cell occupancy at the fixed joins is

~~~text
popcount(L) + popcount(R)
  + max(popcount(X) + cap_Q3(B minus (X intersect T))
        for every square-free edge set X contained in A).
~~~

Every term is attainable locally. The three-cube lookup uses all 4,096 edge subsets with all six physical squares. An incompatible join pattern may be assigned the relaxed score zero for subsequent maximizations. The maximum over all 65,536 join patterns agrees with the inherited unconditioned capacity at every one of the 211 local types used. [Exact score generator](join.cpp)

For cells from two different partitions, there are at most eight shared physical join bits. For each assignment to those bits, maximize each cell's score over all its other join bits. The maximum of the sum at the same shared assignment upper-bounds the pair's actual score. Subtracting this from the sum of the original capacities yields a nonnegative lower bound on the pair's actual deficit. The eight-by-eight weight matrix of two partitions is processed by exact maximum-weight matching. In a perfect matching each actual cell appears once, so the matching cost cannot exceed the sum of the partitions' two prescribed slacks. All chart pairs whose individual slacks are at most nine are tested; omitting other pairs only weakens the necessary conditions. [Pair projections and matching](pair.cpp) · [All eighteen results](pairs4.json)

Six masks had a matching attaining the sum of the two prescribed slacks. **Every matched pair in every such matching must then have actual deficit equal to its own pair cost.** Each cell's nonnegative deficit is at most the pair cost. In particular a cost-zero pair must consist of two physical capacity-attaining cells. The verifier enumerates all eight-factorial permutations for a tied partition pair, retains every matching attaining the required sum, and intersects the necessary individual deficit bounds. For orbit 536452, the forced-optimal eight-bit cell masks are 177, 179, 228 and 242 on zero-based partitions 2, 3, 10 and 12. Every other partition has a zero bitmask. These positions are fed as initial conditions into the frozen physical phase-66 search. Its exact optimal-word restrictions, actual direction counts, all live no-square clauses and exhaustive splits refute this board. The first run used 34 nodes across six marked boards. A deeper run on the same six found exactly the same excluded row. [All matched-cell bounds](force4.json) · [Physical rerun](deeper4.json)

An additional spanning-forest relaxation keeps shared join states on more edges of the bipartite cell-incidence graph. Exact variable elimination along each tree gives an upper bound after the remaining equalities are relaxed. Two deterministic maximum-weight forests were tried for pairs within one unit of the matching threshold. Seven of the eighteen masks reach equality in this supplemental test. Its additional equality is not used in any elimination. Three families of bounded SAT experiments had UNKNOWN results on their reported samples, including four strengthened physical formulas with 22,000 requested conflicts per row. [Tree audit](tree4.json) · [SAT probes](cert-4-0-4-5-22000-solver.json)

## Replay

The first tranche's independent formula/C checks, its optional one-case Lean theorem, and its original 1,866-orbit frontier are replayed by the command below.

~~~sh
python3 -B replay.py --lean /absolute/path/to/lean
~~~

In the same directory, use the following command to independently regenerate the sixteen-join scores, pair/forest bounds, matching equalities and the native physical refutation for the second tranche. The import paths and toolchain match the original stage-66 package. It reads the first tranche's archived residual ledger.

~~~sh
python3 -B replay4.py
~~~

The pair scan used 1.328 CPU seconds, the tree scan 1.842, the all-matchings certificate and first physical propagation 3.266, and the separate deeper physical run 1.831. The bounded SAT pilots used 4.372, 3.780 and 11.392 CPU seconds respectively. After both tranches **1,865 orbits representing 3,708 labels remain**. Their uncompressed physical row file has SHA-256 `3ed48a5c48b30562799adba819d5b6a9d8f3f422b5596e1872b698c60b33d90e`. The separate release list `second.txt` supplements `release.txt`.
