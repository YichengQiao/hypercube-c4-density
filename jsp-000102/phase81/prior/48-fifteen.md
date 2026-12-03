# Minimum-one direction at 53 even squares and repair distance 15

A square-free subgraph of Q₈ with at least 683 edges and this parity profile must have one of **five** square-parity patterns, up to cube isometry. Their zero-based IDs in the canonical list are **77, 858, 859, 860 and 1354**. Each has a unique axis contained in exactly one even square. Along that axis the horizontal counts are 24 and 28. All 624 classes with horizontal counts 26 and 26 are excluded. These results cover all spin assignments and all edge counts at or above the threshold for the 1,486 excluded classes. The five surviving patterns have no known 683-edge realization. [Actual words, signatures and transport maps](classes.json.gz) · [Surviving switch words, source rows and signature fingerprints](cold.json)

| Horizontal split along a minimizing axis | Complete parity classes | Excluded at 683 | Open |
|---|---:|---:|---:|
| 24 + 28 | 867 | 862 | 5 |
| 26 + 26 | 624 | 624 | 0 |

## Why the census covers this case

An all-odd edge set has odd occupancy on each of the 1,792 coordinate squares. A repair toggles edges until all occupancies are odd. The syndrome of a repair is the set of squares containing an odd number of its toggled edges. When the minimum axis count is one, the projection of the crossing syndrome is a single physical seven-cube edge. Stage 47 normalized an appropriate horizontal support from its full seven-cube lists, tried all 448 crossing edges, and copied the layer across the split with that one edge switched. It applied explicit cutting moves and retained switch words of sizes 15, 17, 19 and 21. The 124 words of size 17 have minimum exactly 17 by stage 48. The nine larger words have minimum 19 by stage 47. Thus minimum 15 has complete coverage by the 2,409 words of length 15. This calculation inherits the complete input enumeration and its shorter-radius omissions. [Source list and coverage](../../phase47/geometry/README.md) · [17-edge input check](../seventeen/one.py) · [19-edge verification](../../phase47/geometry/orbits.py)

The census forms the symmetric difference of the seven incident squares of each toggled edge. It checks each source has 53 even squares, minimum direction count one and the stored isometry to its complete canonical square list. Canonicalization moves every corner of maximum incidence to the origin in turn. For the translated syndrome each coordinate has an invariant multiset of its square roles and positions. Sorting those multisets and testing *all* permutations within ties covers the entire isometry orbit. The least encoded square list is the key. This yields 1,491 distinct square syndromes. Together these classes account for all 2,409 input occurrences, and each of the five residual classes has one occurrence. Horizontal counts in the table are calculated directly from all 53 physical positions. The ten classes with two minimizing axes give the same unordered split on both.

The difference of two switch words with the same syndrome is a vertex cut, by path integration around coordinate squares. To shorten a 15-edge word to at most 13, the cut has at most 28 edges. Cube edge isoperimetry bounds the smaller shore by four vertices. A vertex in the shore outside the endpoints of the word has at most three neighbours in the shore. Removing it reduces the cut size and preserves the cut's intersection with the word. It therefore suffices to test shores of up to four endpoints. Direct XOR of physical eight-edge stars tests 10,156,066 nonempty subsets in all, and every representative has minimum exactly 15. [Census checker](catalog.py)

## Density pruning

For degrees d write q(d)=(d−5)(d−6)/2. Let Z count empty squares and O count squares selecting exactly the opposite pair. For every square-free graph of size m, 3m−2048 = Z−O−Σ q(d). The 53 marked squares are the only squares that can contribute to Z or O or be completely selected. Start from the fully odd prefix-parity reference, toggle the fifteen representative edges, and apply vertex spins to the incident edges. The cut lemma implies these spins range over every graph of the assigned square syndrome.

The coarse factors maximize Z−O minus a lower charge on known vertex stars. For a fixed spin assignment each charge is minimized over the unassigned incident bits. Bucket maximization stores the nonnegative losses from each elimination. The reverse traversal subtracts losses and the minimum remaining extra vertex charges, with the first spin fixed by global complement symmetry. A complete traversal with upper score less than 1 excludes every 683-edge candidate on the syndrome. A missing width plan, a reached node limit or a surviving full assignment contributes zero exclusions. The cutoff on a traversal is strict. [Original physical integer proof](../charge/README.md) · [Width planner](../seventeen/plan.hpp) · [15-edge specialization](batch.py)

| Pass | Input | Newly excluded | Remaining |
|---|---:|---:|---:|
| Width 14, up to 100,000 nodes | 1,491 | 1,228 | 263 |
| Width 17, up to 1,500,000 nodes | 263 | 239 | 24 |
| Width 19, up to 10,000,000 nodes | 24 | 10 | 14 |
| Quarter-unit degree tangents with shared physical spins | 14 | 8 | 6 |
| Degree tangents after changing physical coordinates | 6 | 1 | 5 |

The tangent term only redistributes charge. If a vertex x has mₓ recognized neighbours, rₓ selected among them, and actual degree d, then d≤rₓ+8−mₓ. For λ≥0,

    4q(d) ≥ min_{s allowed by the smaller star} [4q(s)−λ(5−s)] + λ(mₓ−3−rₓ).

Indeed the minimum is at most the value at d, and mₓ−3−rₓ≤5−d. Subtract this coarse bound from the fine minimum with the full known neighbourhood for each local spin assignment; the resulting loss is nonnegative, verified in every generated table. The second recursion uses the full loss tables and a separate Gray-code maximizer. The final exclusion of 1351 took 73,854,355 viable nodes and zero terminal assignments reaching four quarter-units. The other five relabelled runs reached their caps. [Tangent implementation](../seventeen/duals.py) · [Tangent receipt](tangents.json) · [Re-labelled final pass](last.json)

Optional probes tried alternate changes of coordinates, exterior spins and a weighted average of the fully odd source and target charge identities. A further shore-weighted test used Q_even−Q_odd equal to the signed number of selected wedges centered on the two shores, since the degree sums on the shores agree. These probes removed no additional class. Their receipts are retained separately and are outside the proof replay. [Coordinate probe](rotate.json) · [Exterior-spin probe](expand.json) · [Source-charge probe](source.json) · [Shore-weighted probe](shore.json)

## Replay

From the project directory containing phase48, run the following in Linux or WSL with Python, NumPy and a C++20 compiler supporting POPCNT.

~~~sh
python3 -B phase48/fifteen/replay.py
~~~

The default rebuilds the entire canonical list, directly checks all four-vertex shores, recompiles both exact maximizers and reruns the first successful exclusion for each of the 1,486 excluded classes. It verifies the IDs and physical fingerprints in the remaining list. Exploratory computations that reached their cap are skipped. The final replay took 35.136 local CPU seconds, 36.446 seconds elapsed and 172,768 KiB peak resident memory. The dedicated first three passes, including their capped trials and compilation, used 8.54, 5.17, and 6.55 CPU seconds. The 14-case tangent search used 23.58 and the last six-case re-labelling pass used 19.35 CPU seconds. Recording the full search is optional. [Measured proof replay](cold.json) · [Primary receipts](low.json.gz) · [Second pass](middle.json.gz) · [Third pass](tail.json.gz)

