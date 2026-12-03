# One-sided distance to odd shores

For a cut normal to $k$, preserve every crossing edge. On the two horizontal shores allow arbitrary insertions and charge one for every removed selected edge. Minimize this charge over graphs in which each horizontal square has odd occupancy. Vertical squares need not stay square-free. This is the distance in [Deletion75.twoDeletions](../Deletion75.lean). In particular, distance zero permits additions.

## Exact test through two deletions

On an edge in direction $j$, let $b_{xy}$ be the parity of bits strictly below $j$ in $x$. This labelling has odd sum on each coordinate square. Two such labellings differ by a vertex coboundary on each shore. Indeed, to integrate their difference from a fixed vertex, any two walks with the same endpoints can be reduced to the same sorted list of flips. Exchanging consecutive distinct flips changes the path sum by a square sum of zero. Consecutive equal flips cancel.

Every selected horizontal edge retained in an odd-shore repair must therefore satisfy
$$t_x\oplus t_y=1\oplus b_{xy}.$$
Conversely any vertex labels define an odd-shore repair by setting the horizontal edge indicator to $t_x\oplus t_y\oplus b_{xy}$. The missing edges place no further constraints. The objective is the number of violated equations on the originally selected horizontal edges.

[distance.py](distance.py) builds a spanning forest of those edges. Each chord gives a fundamental cycle. Form a bit vector of cycle discrepancies and for each edge a column indicating which fundamental cycles contain it. The chord columns are unit vectors. For a tree edge, XOR all endpoint incidences of chord bits in the subtree below it. The result is its column because a chord crosses the corresponding cut precisely when it has one endpoint below the edge. A set of violated equations is realizable exactly when the XOR of its columns equals the discrepancy vector. This follows by toggling those right-hand sides and integrating along the forest. The test looks up the vector itself and then its XOR with each column. Code 3 means **at least three**, unless separately certified below. For codes 0 through 2 the checker reconstructs a minimizing repair and verifies every horizontal square.

## Positive and negative controls

The exhaustive three-cube comparison uses all 4,096 edge masks and all 128 assignments with odd squares. The respective counts at distances 0, 1, 2 and 3 are 2,832, 1,186, 77 and 1.

The default eight-cube inputs are the [attributed all-odd construction](../../../verification/q8_odd_square_682.json), [phase-64 control](../../phase64/layers/control.edges) and three [phase-74 examples](../../phase74/walk/README.md). Source attribution is retained in the upstream files. No further third-party inputs are redistributed here. The five inputs contain four distinct labelled graphs. The all-odd graph has distance zero on all eight cuts. Each of the three other graphs has distance zero on one cut and one on each of the other seven. [checked.json](checked.json) gives the removals and additions, never conflating the two. It identifies graphs by the SHA-256 of the concatenated sorted byte pairs.

A **680-edge** construction lies outside the one-removal family on every cut. Starting from [A682.edges](../../phase74/walk/A682.edges), insert $(5,37),(33,37)$ and delete $(5,69),(33,41),(36,37),(37,39)$. All 1,792 squares were checked. There are 32 even squares and no full square. The exact deletion distances in axis order are
$$ (3,2,2,2,3,2,2,3). $$

[control.json](control.json) gives 19 explicit cycles, pairwise edge-disjoint within each cut. Each selected cycle omits the cut direction and disagrees with an all-odd reference on an odd number of its edges. Every odd-shore repair must therefore omit at least one selected edge per cycle, by the coboundary argument. For an upper bound, take the reference obtained from A682 by replacing $(165,167)$ with $(37,165)$. On cuts 3 and 6 toggle the star at vertex 37 in this reference. Copy its horizontal edges and keep the original crossings. The reference was checked to have only odd squares and the removed-edge count equals the number of cycles. This certifies the exact values independently of the fundamental-cycle search.

## Replay

~~~sh
python3 -B distance.py
python3 -B control.py --emit /tmp/control680.edges
~~~

Both commands use the standard library only. The default distance checks took 0.094 CPU seconds. Discovering and checking the 680-edge example took 0.031 CPU seconds. The optional local-only survey `--archive` requires a separate private ledger and earlier datasets outside the release. Its results play no role in these controls.

The distance program and the explicit cycle certificates have no Lean proof here. [Deletion75.sharp](../Deletion75.lean) gives the sharp bound 682 for each fixed cut when the deletion distance is at most one. The stronger [small-repair arguments](../construct/SMALL-REPAIRS.md) have further paper-level steps. The 680-edge example demonstrates that the distance condition is substantive. It does not determine the maximum outside the one-removal family or rule out 683.
