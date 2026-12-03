# Profile A, opposite-facet index 4

**Result.** Index 4 is impossible. Equivalently, for any two square-free seven-cubes with the complementary quota vectors below in a shared frame, the common graph has a matching of at least 44 edges. This conclusion uses native finite enumeration.

Take a graph on the eight-cube with no four-cycle and directional counts $(88,85,85,85,85,85,85,85)$. The question here is whether a facet normal to an ordinary (85-edge) direction can have counts
\[
(38,40,41,41,42,44,51).
\]
The distinguished direction is last. In the same frame its opposite would have counts $(47,45,44,44,43,41,37)$. This is index 4 of the [opposite-facet census](../../phase84/spectrum/REVERSE.md).

## Physical reduction

Two opposite seven-cubes can be joined at a set of crossing sites precisely when the sites are independent in the graph of their common edges. Every forbidden square across the cut has one edge on each facet with exactly the same address. Thus 85 joins allow at most 43 omissions. By Kőnig's theorem, the maximum matching in that bipartite common graph has at most 43 edges. Conversely, that bound permits 85 joins.

The 264 ordinary edges on the opposite facet force both six-cube sheets to attain 132. The prior census gives 158 possible sheet pairs with 184 possible completed facets, up to simultaneous isometries preserving the quotas. We use the given frame of each representative and all placements of the near chambers. The two equal near counts of 41 impose no additional symmetry assumption.

Cut the two facets along the 38 and 40 directions of the near facet. In each near five-cube chamber the number $h$ of absent distinguished edges is 2, 3 or 4, and the ordinary size is at most $36+2h$, by the [chamber bounds](../../phase82/forty/TIGHT.md). Each side of the 38 cut has at least five holes, by the [split bound](../../phase84/spectrum/README.md). The four $h$ sum to 13. The four ordinary quotas $(41,41,42,44)$ sum to 168. Hence the total deficit below the chamber bounds is two.

Generate the deficit-zero, deficit-one and deficit-two chamber banks by the [slot enumeration](../../phase85/q5/README.md). This allows every occupancy and assignment of edges to the two sheets consistent with the specified deficits and square restrictions. The banks have 155, 8,594 and 337,256 representatives, with 230 ordered quota types after coordinate permutations. The labels of the four chamber positions are the two cut bits, with the 38 bit varying fastest. Sum the four quota vectors and test the two link totals. The [inherited link bounds](../../phase87/q1/README.md) use the 130-and-higher six-cube projection and direct relative matchings. We generate 47 additional price rows for links and 40,705 outer price rows. The latter use the physical opposite chambers, with the near quotas transported by the same isometry. The 736 opposite chambers have 302 canonical words.

There are 13,680 eligible ordered arrays. Requiring the sum of the four minimum outer losses to be at most 43 leaves 1,252,470 pairs of a far label and an array. The [tight adjacent chamber test](../../phase85/q5/joint.cpp) leaves 822,327. When its comparison cap is reached, the unfinished price is retained as a lower bound.

## Common edges and four-chamber decision

Group labels by connected components of the relation of differing in two edge bits. Use the union of surviving arrays, and record for each array which labels admitted it. There are 53 pairs and 26 triples. Their intersections require 375,257 component-array decisions.

For an actual near placement the loss in a chamber is bounded below both by the common-graph matching size and by the smallest of the original label prices. Charge the larger bound. At a sum of 43, every chamber must attain equality. When the matching size equals the charge, all sites exposed by any maximum matching are compulsory. When the scalar bound is strictly larger, assign the empty compulsory set. This argument requires only edge inclusion for the common graph.

Use the [physical placement search](../../phase86/links/README.md) and [scalar-price extension](../../phase87/q1/README.md). The four link capacities are bounded by independent-set sizes on the corresponding pairs of chambers. At zero outer slack, a link site is forbidden if the far copy is present and both outer endpoints are compulsory. At a complete choice of four chambers, test the three quota groups (85, 38 and 40) and branch on omissions in remaining forbidden rectangles. A surviving intersection must pass a test on at least one coherent original label. The labels are alternatives. A reached array limit leaves the array unresolved.

### Pricing the chamber with deficit two

When there is a deficit-two chamber, the other three have deficit zero. They form a path. For each placement of its midpoint, minimize each neighbor's charge over placements allowing the required number of links to the midpoint. If one neighbor has no minimizer allowing these links after the zero-slack bans, charge one more unit. Indeed, either a neighbor exceeds its minimum or the aggregate charge must be strictly below 43. Take the resulting maximum allowance for the deficit-two chamber over all midpoints.

Two versions of this calculation are recorded. The first restores the initial allowance when its neighbor search exceeds 30,000 comparisons. For the second version, the midpoints have nondecreasing score. After 220,000 comparisons the unfinished midpoint and all later ones cost at least the current score $m$. With the unconditional lower bounds $l,r$ for the neighbors, an upper bound on the allowance is
\[
\max\{\text{maximum over finished midpoints},43-m-l-r\}.
\]
The unfinished midpoint is included in the second term. An unfinished neighbor minimization never provides a binding lower bound. [tight.py](tight.py) selects the exact source version by component. The optional subdivision after allocation failure changes only the batches of array indices.

[Path88.lean](Path88.lean) uses the matching partitions and actual Boolean site selections of Price87. **Path88.obstruction** shows that compulsory sites and a matching on the remaining link sites contradict a supplied link quota. **Path88.strict** derives the strict unit from such an obstruction at simultaneous neighbor minima. **Path88.suffix** verifies the bound when the prefix is certified and the remaining midpoint losses are at least $m$. The compiled [axiom log](lean.json) reports propext and Quot.sound for the first and third, plus Classical.choice for the second. The physical catalogues, prior restrictions, implementation of matching and generation of the certificates used in the inequalities remain external to Lean.

## Recorded decision

Every one of the 375,257 component-arrays terminated with status zero. The 117 successful workers examined 25,529,331 complete tuples, all rejected on the common graph. The largest array took 68,220,947 counted steps, and the sum was 19,863,248,407. No unresolved array or original-label retry remained.

Successful worker time was 1,589.65 CPU seconds and peak child RSS was 1,832,336 KiB. The five search invocations took 161.81, 373.02, 390.12, 387.34 and 344.69 CPU seconds, including compilation, input preparation and retries. Component 43 required smaller batches after memory allocation failed. Interrupted attempts give no exclusions. Price preparation used 76.91 CPU seconds, the tight-pair test 24.33 and plan reconstruction 2.92. The saved-record check took 6.89 CPU seconds. The three additional native checks took 10.51, 6.11 and 37.17 CPU seconds respectively.

## Reproduction

Use Linux or WSL, Python 3.11+ with assertions enabled and GCC C++20 on a CPU with AVX2 and BMI2. For the saved records and input attribution run

    python3 -B summary.py

For independent physical checks, the scalar-worker control and the three Lean implications run

    python3 -B atlas.py
    python3 -B vector.py
    python3 -B control.py
    python3 -B lean.py --lean /path/to/lean

The atlas check uses the same native chamber generator and separately checks every physical square, all ordered quota types and all 736 canonicalizing motions. The vector check tests all 61,440 images of singleton edges against direct endpoint motion and 17,825,792 comparisons against scalar population counts. Permutations, translations and incidence maps commute with unions of singletons. The two vector passes greedily find disjoint conflicts and can only underestimate the matching size. The scalar control checks every square of all 184 far facets and the splitting of their words and component intersections. It repeats the full 2,083-array component headed by 73 with the scalar worker, comparing every decision, step count and bank statistic.

The scalar worker additionally repeats 281 arrays in the last batch of component 5 with the original 30,000-comparison limit and without the sorted-suffix refinement. This generates 3,330,896 deficit-two placements, compared with 522,100 in the refined worker. Both exclude every array. These controls retain the same chamber enumeration and search logic.

To repeat all calculations at this stage, also run

    python3 -B base.py
    python3 -B search.py
    python3 -B run4.py

The last command reruns each saved batch and compares the complete deterministic record. Optionally pass one or more component numbers. The native binaries and their chamber cache are built in a fresh temporary directory. The previous census and its upstream six-cube catalogues can be rebuilt using the links above. The default commands do not modify the evidence. The aggregate SHA-256 in [summary.json](summary.json) binds the sorted worker names and file hashes. Text source locks normalize line endings. Each worker includes the hash of its reconstructed input and generated C++ before preprocessing. Worker rows give the array ID, complete tuples, original-label retries, counted steps and status (0 excluded, 1 surviving, 2 capped).
