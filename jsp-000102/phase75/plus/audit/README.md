# Independent local checks and a graph outside the two-removal class

[The 679-edge graph](outside.edges) is square-free and has minimum deletion distances to odd shores
$$ (3,3,3,3,3,3,4,4). $$
Every coordinate cut therefore fails the hypothesis of the upper bound for at most two removals. This example has 45 even squares. It does not satisfy all the necessary conditions for 683 edges.

Starting from the [phase-74 graph](../../../phase74/walk/A682.edges), add $(5,37),(37,53),(48,52)$ and remove $(4,5),(36,52),(37,39),(37,101),(48,49),(48,50)$. The all-odd reference replaces $(165,167)$ with $(37,165)$ in the phase-74 input. For cuts 0 and 3 toggle the star at vertex 37 in the reference. Keep original crossing edges and take the horizontal edges from the respective reference. These give the claimed upper bounds. The [26 cycles](positive.json) lie in the selected horizontal edges and are edge-disjoint within each cut. Each has an odd number of disagreements with the reference, so at least one of its edges must be removed in any odd-shore repair. See the [coboundary proof](../../distance/README.md). This proves the matching lower bounds. The program checks every square and all cycles, then independently excludes distances zero through two using fundamental-cycle equations. The SHA-256 of the sorted endpoint bytes is `9f6e2af0f0f668a2ffa8cf8a8fa427c065e6561db8eb9d5919b98ede8553247a`.

## Tests of the two-deletion argument

[The direct check](audit.py) tests the geometry after the budget step of [the proof](../README.md). Fix the first removal from crossing position 0 to noncrossing position 1 by translation and permutation. Try every ordered second removal in the same shore with consistent endpoint statuses. Exclude as a blocker any square with another removal and as a full-square addition any edge touching a known noncrossing position. Every pair of additions must occur in different blockers for each removal. Among the 882 possible second removals, all common blockers in the incident case use the shared vertex. For disjoint removals three simultaneous payments are impossible. Of the two-payment patterns, 30 parallel ones force a selected square. All 30 nonparallel ones have the form in the proof, up to axis permutation.

The script then enumerates the four exterior arms up to their ordering and all central bits in the one-edge argument. Exactly 19 multisets satisfy the relaxed arm totals, each forcing the central data and one displaced crossing stated in the proof. None satisfy the final two consequences of the signed-degree calculation. This numerical check takes those two consequences as inputs. The preceding degree budget and the signed-degree argument were checked on paper. The four independent reverse-unit-propagation refutations in the parent directory were also replayed. This directory has no Lean theorem.

## Replay

~~~sh
python3 -B audit.py
python3 -B positive.py
~~~

The checks use the Python standard library. They took 0.109 and 0.016 CPU seconds respectively. A first discovery trial without the early reference test reached its nine-second cap. The improved [local search](find.py) found the graph in 2.78 CPU seconds. Discovery is optional and timed. Replaying the explicit certificates has no search timeout.
