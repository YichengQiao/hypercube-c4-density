# Independent count of maximal seven-cube facets

Fix 52 edges in the distinguished direction of a square-free seven-cube and exactly 246 in the other six directions. Keep the ordinary spectra compatible with the two 132-edge layers on the opposite facet of an eight-cube with ordinary column totals 85. Call a seven-cube **ordinary-maximal** if no ordinary edge can be added while maintaining square-freeness. This definition keeps the distinguished edges fixed.

There are **774,146 ordinary-maximal seven-cubes up to cube isometry** in this domain. The 794,272 graphs in the covering list identify sheet exchange and the isometries used to select the trit representatives. They retain some duplicates under symmetries of an individual representative. The table distinguishes those numbers. No extension to a square-free eight-cube is asserted. Six additional spectra allowed by the elementary prism bounds were outside this domain because they were incompatible with the two 132-edge layers.

| Ternary slot counts | Before trit orbit reduction | Trit orbits | With an ordinary-maximal coloring, before / after reduction | Covering list of ordinary-maximal graphs | Isometry classes of graphs |
|---|---:|---:|---:|---:|---:|
| 516 ordinary masks | 15,003 | 10,919 | 15,003 / 10,919 | 728,288 | 713,844 |
| Undominated on the two exceptional masks | 34,250 | 6,441 | 34,250 / 6,441 | 24,401 | 22,385 |
| Dominated on the two exceptional masks | 941,044 | 185,667 | 68,382 / 13,722 | 41,583 | 37,917 |
| Total | 990,297 | 203,027 | 117,635 / 31,082 | 794,272 | 774,146 |

"Before reduction" counts words indexed by the chart coordinate frames in the [earlier classification](../p246/README.md). The seven-cube has a unique distinguished axis since no other axis exceeds 44. Its cube isometries therefore act on the six ordinary coordinates by a signed permutation and may exchange the two layers.

## Independent orbit audit

The primary enumeration groups ternary words by sending a given hole to each possible image and trying every axis permutation preserving the hole set. This suffices because the image of one vertex and the axis permutation determine the translation.

[orbits.cpp](orbits.cpp) instead tries all 46,080 signed permutations for each of the 518 hole masks. No two are isometric. For each mask it computes the stabilizer and checks that none of the distinct quota vectors in that frame transform into one another. It then expands each supplied trit representative under the stabilizer of both the hole mask and the quota. It verifies the entire 192-slot word of each image and compares the stabilizer order and the number of distinct images with the primary records. The image sets must be disjoint and exhaust the expanded source words in each category. All 1,012,465 transformations in this last comparison passed. This directly checks the primary orbit reduction, independently of which trit representative was chosen.

## Counting maximal colorings

A slot of count zero is vacant, one takes the color of its layer, and two occupies both layers. The verifier checks from the actual addresses that every doubled slot touches a hole. It makes the 240 horizontal squares from pairs of neighbors of their smallest vertex.

Every horizontal square without a vacant slot must see both singleton colors. In [check.cpp](check.cpp) a square with only two distinct signed singleton variables identifies them up to a sign. This reduction is iterated, storing relative signs on component links. It uses no information about the reference coloring beyond the initial check of that example. Remaining nonmonochromatic constraints become signed clauses.

An absent ordinary edge must complete some square if added. At a singleton slot with two present heavy endpoints the other layer already blocks the edge. Otherwise each absent color must have a horizontal square through the slot with that color on all three other edges. An empty slot needs such a witness for each color. These requirements are disjunctions of conjunctions of signed color literals, distributed into clauses. Duplicate terms and tautological clauses may be removed. The counting recursion propagates unit literals and branches both ways on a variable in an unsatisfied clause. If all clauses are satisfied, every remaining free bit contributes a factor two. The first component is fixed to account for exchanging layers. Each legal coloring has singleton slots, so this exchange acts freely.

The results match the separate [physical enumeration](../colors/fill.py) **on every one of the 203,027 trit representatives**. [check.json.gz](check.json.gz) contains the per-row counts. Weighting nonzero rows by the sizes of the corresponding chart-frame orbits shows that 68,382 of the 941,044 dominated trits have some ordinary-maximal coloring. The other 872,662 have none. This complete count supersedes the prevalence estimate one might infer from the earlier 400-word pilot. The pilot's distance observations remain sample-specific.

## Isometries of a fixed trit

For each symmetry $P$ preserving the holes and the trit, count the solutions of the same clauses with $c_{Pe}=c_e\oplus b$ on singleton slots, first with $b=0$ and then with $b=1$. These are the fixed-point conditions for the spatial symmetry with or without layer exchange. The first component remains fixed so each count is already halved. Burnside's lemma therefore divides the sum by the order of the spatial stabilizer alone. Under the identity the count with $b=1$ vanishes.

[burn.py](burn.py) uses this calculation for 1,249 nonempty trit representatives of nontrivial stabilizer. The others need no adjustment. [explicit.py](explicit.py) independently recovers every coloring in those 1,249 cases using the primary enumeration, tries every stabilizer image and both sheet orders, and deduplicates the explicit strings. The two orbit counts agree for each representative.

## Replay and dependencies

Use Linux or WSL, Python 3 and G++ supporting C++20. Run these commands from this directory.

~~~sh
python3 -B orbits.py
python3 -B check.py
python3 -B burn.py
python3 -B explicit.py
~~~

The individual commands took 4.978, 8.333, 3.739 and 2.844 CPU seconds. [orbits.json](orbits.json), [check.json.gz](check.json.gz), [burn.json.gz](burn.json.gz) and [explicit.json](explicit.json) record input fingerprints and results. These are finite native computations. The reduction of arbitrary graphs to admitted charts depends on the [earlier projection and refutations](../p246/README.md). This audit does not formalize that step in Lean.

The [complete repeat of the 3,594 preceding refutations](../p246/cold.json) independently regenerated the geometric census and every signed trace, compared their fingerprints and ran the C checker again. It took 301.516 CPU seconds and 305.341 elapsed seconds, with peak memory of 397,948 KiB. Its command is `python3 -B replay.py` in the `p246` directory. This repeat used an initially smaller checker buffer. The additional seven-case check used the stock allocation.
