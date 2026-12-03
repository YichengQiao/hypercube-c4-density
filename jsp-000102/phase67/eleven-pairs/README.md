# Seven-cube controls with 29 missing joining edges

Both opposite-facet possibilities left by eleven heavy holes on the near facet occur as real square-free **seven-cubes**. With 35 crossing edges, a 131+132 pair gives 298 edges and a 132+132 pair gives 299. These graphs verify the isolated opposite-facet geometry. A full profile-A eight-cube would also need the other facet, its direction counts and the 85 joining edges to be jointly compatible.

For each candidate pair of physical six-cubes, compute a matching and a vertex cover in their common horizontal edge graph. Check the former edge by edge and the latter against every common edge. Their equal sizes certify both optima by weak duality. The complement of the cover is a largest set of possible crossing addresses. A square using the crossing axis is full exactly when both endpoints of a common edge have a selected crossing edge. Thus a matching number at most 29 permits 35 crossing edges among 64 addresses. For each witness the verifier constructs the entire edge list and independently enumerates all 672 physical coordinate squares.

| Horizontal layers | Matching 28 | Matching 29 | Matching 30 | Matching 31 | Matching 32 | Placements permitting 35 crossings |
|---|---:|---:|---:|---:|---:|---:|
| 131+132 | 1 | 9 | 31 | 84 | 67 | 10/192 |
| 132+132 | 5 | 8 | 57 | 32 | 90 | 13/192 |

The deterministic sample used four bottom and three top atlas entries, two coordinate permutations and eight relative translations per size. Identifiers and the relative maps are in [checked.json](checked.json). Every witness in that file includes the lower and upper vertex numbers of every selected edge.

* In the 131+132 sample, bottom and top are atlas entry 0 in their respective catalogues, with top translation 3. The matching number is 29. The numbers of squares with 0,1,2,3,4 selected edges are 0,111,6,555,0.
* In the 132+132 sample, both are entry 0 and the top translation is 54. The matching number is 28. The square histogram is 0,108,6,558,0.
* An existing 302-edge facet independently supplies both sizes. Its two 132-edge layers admit 38 crossing edges. The verifier computes a maximum matching of 26 on their intersection, chooses 35 crossing edges and checks all squares. Removing edge (0,8) of the bottom layer gives the other control. [Existing 302-edge facet catalogue](../../phase64/census/facet302.json)

Run **python -B check.py** in this directory. Standard-library Python checks the input hashes, the matching and cover controls, all four edge tables and the two sample distributions. The recording run used 0.094 CPU seconds and the repeat used 0.078. The sample counts include possible isometric placements; they measure only this specified sample.

## Two exact eight-cube extension questions

Fix each of the first two seven-cubes as the facet with bit 7 zero. Every one of its 448 possible edges receives a unit clause. The 448 edges in the opposite facet and all 128 joining edges are free. The physical clauses forbid all 1,792 coordinate squares. Cardinality networks impose the eight directional totals of profile A with bit 6 heavy. For the 298-edge input the required six ordinary counts inside the new facet are (45,42,42,40,40,38); for the 299-edge input they are (45,41,41,41,41,37). Both require 53 heavy edges in the new facet and 85 joining edges. These conditions are exactly equivalent to extending the specified labelled far facet to a square-free 683-edge graph with these directional counts.

Both formulas have 20,972 variables and 32,178 clauses. The bounded Glucose4 runs returned **UNKNOWN** on both. The requested cap was 40,000 conflicts per case; Glucose checks its budget at internal boundaries and reported 42,651 and 40,358 conflicts. Generation and solving used 1.925 CPU seconds together. Neither a satisfying extension nor an exclusion was obtained. The formulas have separate SHA-256 digests in [extensions.json](extensions.json). On Linux with python-sat 1.9.dev25 available, run **python3 -B extensions.py** to regenerate both formulas and repeat this diagnostic. These two fixed-facet questions are separate from the physical seven-cube controls.

