# Distance-six opposites of facet 2 in profile A

Assume that an ordinary cut of a square-free eight-cube with profile
A has a near facet with quotas $(38,40,40,42,42,44,51)$, the last
direction distinguished. The opposite $F$ then has quotas
$(47,45,45,43,43,41,37)$ in the same frame. Its distance from
all-odd square labellings is **at most four**. The calculation
excludes all 215 distance-six opposite labels. It does not exclude
the entire near spectrum.

## Reduction

The [phase 90 enumeration](../../phase90/even/README.md) gives all
possible opposite sheets and joins up to simultaneous isometries
preserving the shared quotas. After its exclusions, the nearest
all-odd word is unique and the distance is 0, 2, 4 or 6.
[groups.py](../six7/groups.py) extracts the 215 distance-six physical
labels and their 65 distinct nearest words. We independently check
candidate square-freeness, all 672 parities of each base, the full
quota vectors and the within-pair Hamming distances. Completeness and
the minimum distance rely on the earlier result.

The 85 edges crossing the cut must join an independent set in the
graph of edges common to the two facets. At most 43 sites can be
omitted. Split both facets again on the first two coordinates, i.e.
the 38 column and the first 40 column of the near facet. All near
placements are tried in the **original opposite frame**. The second
40 column has no imposed symmetry with the first. As in the
[chamber proof](../../phase88/q4/README.md), the four near five-cubes
have 13 distinguished holes in total and 168 ordinary edges. Their
deficits below $36+2h$ sum to two. The same chamber catalogue and
link bounds apply with ordinary quotas $(40,42,42,44)$.

Within each nearest-word class take groups of at most four physical
labels of pairwise distance at most two. The source is a partition
key only. No joining constraint is imposed using the source as a
substitute for $F$. For each group take the union of the surviving
quota arrays. Keep all original labels admitting each array.
Inside a chamber a lower bound on omissions comes from a matching
in the common edges of the near chamber and the intersection of the
group. Another comes from the smallest individual chamber price.
Take their maximum. When the scalar price strictly exceeds the
matching size, impose no compulsory sites from that matching.
The [earlier placement worker](../../phase88/q4/README.md) tests
link capacities, then full near placements and forbidden rectangles.
Original-label tests, if required, use coherent choices of $F$.
Reaching a search limit leaves a case unresolved.

## Results and reproduction

Of 11,564 possible arrays per label, 527,042 label-array pairs pass
the scalar screen and 248,178 pass the tight-neighbor check.
There are 187,725 distinct group-array decisions across 160 groups.
All completed with status zero. No limit was reached. Hence only
48,608, 47,978 and 4,171 opposite classes, at distances 0, 2 and 4
respectively, remain as candidates before testing extendability.
The [copying bound](../../phase81/Shore81.lean) and the earlier global
distance floor of 15 imply at least seven even squares across this
cut.

Run from this directory on Linux or WSL with Python 3 and the
predecessor sources and tables in their project locations.
Rebuilding requires GCC C++20 on x86-64 with AVX2 and BMI2.

    python3 -B replay.py
    python3 -B replay.py --pilot
    python3 -B replay.py --full

The default reconstructs the physical labels and checks every planned
input, source hash, output, cap and index in [the placement
ledger](placements.gz) against [the summary](summary.json). It reads
saved prices and decisions. The pilot also recompiles the placement
worker and reruns groups at positions 19, 79 and 139 in cost order.
Full replay recomputes the prices, screens and all worker decisions.
To rebuild the upstream census separately follow
[phase 90](../../phase90/even/README.md). The finite catalogue,
matching and placement results are native computational inputs.
We supply no new Lean proof of the exclusion.

Preparation took 107.38 CPU seconds and the two placement runs
252.01 in all, including compilation and setup. The placement
workers alone used 236.51 CPU seconds and 1,147,292 KiB peak RSS.
Initial ledger packing and checks took 4.06 CPU seconds.
The [fresh pilot](pilot.txt) took 15.43 CPU seconds. We ran the full
calculation once and separately repeated the three sampled groups.

The optional command below estimates the number of groups for
distance four. It performs no placement decisions.

    python3 -B forecast.py

The 4,171 labels have 548 nearest words, with 464 singleton classes,
and 554 distinct pairs of six-cube sheets. A simple greedy partition
with at most four labels and pairwise Hamming distance at most two
uses 2,093 groups. Allowing distance four gives 2,024. These counts
use a different ordering from the distance-six placement plan.
