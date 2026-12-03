# The two-position branch at 53 even squares in all direction profiles

In a square-free 683-edge subgraph of the eight-cube, the set of
even-occupancy squares cannot be isometric to the odd-intersection
square set of any 15-edge word in the five lists below. This includes
the complete two-position branch. No restriction on the eight directional
edge counts is imposed.

For the branch statement assume 53 even squares, least directional
defect count nine and a minimizing axis with 16 and 28 horizontal defects
on its two shores. In the previous normalization the lower minimum
repair has size four. The two-position branch has upper minimum
repair size nine and a two-site vertical shore. The adjacent and
distant lists exhaust the cases of Hamming distance one and at least
two between the positions. The earlier
[chart comparison](../../phase59/charts/coverage.json) counts
$5439+7022-4300=8161$ distinct square syndromes up to isometry
in their union. This audit rechecks every row of both lists, including
the overlaps. It also checks the three historical auxiliary lists
directly, including all 3,521 rows of the distance-two ledger.

The number of tested rows across the five lists is 17,620, **with
multiplicity**. The 8,161 count is for the first two lists only.
The independent physical rejection of each row needs no deduplication
and uses no parity test specific to profile A. The geometric lists'
completeness for this branch is inherited from
[the original enumeration](../../phase59/adjacent/README.md)
and [its reconstruction bundle](../../phase59/upstream/README.md).
In particular, these five lists do not purport to exhaust the
different normalization with upper repair size eight and a three-site
vertical shore. This result alone settles neither that normalization
nor the full 683-edge question.

## From an actual graph to tested bits

Transport the graph by the cube isometry witnessing the syndrome match.
For the corresponding row $W$, toggling precisely $W$ makes all
squares odd. Call this source $H$, the target $G$, their union $U$,
the deletions $M=H\setminus G$ and the additions $A=G\setminus H$.
Thus the actual target determines one of the role masks examined for
this word. This reasoning does not require the edits in the given
row to be the ones in any prior representation of the graph.

Use the earlier universal distance floor of 15 for a square-free
683-edge graph, the minimum of nine empty squares and the impossibility
of hitting all empties with four physical edges. These are inputs
to the new computation. The degree price
$q(d)=(d-5)(d-6)/2$ and the wedge identities are derived in the
[component proof](../broad/README.md). They give
$5\le r=|M|\le7$, source degree charge $22-3r$ per parity shore,
and the two exact equations

$$P(U)-O(U)-Q(U)=1+3r,\qquad Z(G)-O(G)-Q(G)=1.$$

Here $P,Z,O$ count full, empty and opposite-pair-only squares, and
$Q$ sums $q$ over the vertices. Untouched squares are odd in all
three graphs. A full union square requires at least one deletion
and an odd number of additions. An empty target square avoids
all additions and meets an odd number of deletions. If four
physical edges cover the possible empties, they cover the actual
empties as well. The first worker uses these tests in mode one.

The second worker enumerates possible full union squares. On a
candidate with two edits the two unchanged edges have identical
source status. On one with three or four edits fullness is forced
by oddness. The worker branches on the two-edit case up to the
allowed full-count loss. The source is represented by arbitrary
vertex bits against a fixed odd signing. This parametrization is
complete because a labelling even on every square is a cut.
Lower bounds on degree charges use intervals, and square
propagation enumerates the eight odd source words on each touched
square. A branch reaching the depth limit without a contradiction
is retained.

The [additional local tests](../connected/README.md) apply to
arbitrary 15-edit words. They do not require connectivity or a
particular cancellation loss. In particular each deletion needs
two private full union squares, and the number of full union
squares with just one specified addition equals its source
blocker count. The worker checks this count and the source
signed-neighbor identity by interval arithmetic. On replacing a
touched target star by either odd source star, a nonnegative
edge gain $b$ requires more than $b$ distinct off-star additions
on potentially full squares. Otherwise remove the offending
additions and pad with others to obtain a closer 683-edge target.
This is why the distance floor must hold at arbitrary defect
counts, also for the modified target.

## Results and replay

| List | Rows | Passing counts | Passing cover | Rows sent to physical check | Propagation nodes | Retained roles |
|---|---:|---:|---:|---:|---:|---:|
| Adjacent | 5,439 | 1,151,915 | 910,453 | 5,439 | 5,228,731 | 0 |
| Distant | 7,022 | 1,444,837 | 1,109,646 | 6,968 | 5,203,228 | 0 |
| Far | 1,406 | 253,000 | 187,972 | 1,406 | 594,083 | 0 |
| Four earlier rows | 232 | 45,829 | 45,762 | 232 | 153,386 | 0 |
| Distance-two residual | 3,521 | 751,574 | 585,915 | 3,467 | 3,149,488 | 0 |

Run the following here on Linux or WSL with Python 3.10+ and
g++ supporting C++20.

~~~sh
python3 -B full.py
~~~

This recomputes the physical validity and 53-square weight of
every support, checks the uncompressed input digests against
the stage-59 manifest, compiles both workers in a temporary
directory, and compares all counts, output hashes and survivor
lists with [checked.json](checked.json). The final depth is 20.
An independent rerun took 36.72 CPU seconds, 37.48 elapsed
seconds and 125,248 KiB peak memory.

The [input resolver](../../phase59/charts/merge.py) imports
the stage-57 canonical key and names the five compressed word
lists. The stage-59 upstream support archive supplies the
first four lists if absent on disk. The fifth list must be
provided separately at `phase56/ledger/remaining.txt.gz`.
The other
source dependencies are the two C++ files in stage 79 lights
and the stage-80 connected files for the star and field tests.
The single-list pilot is unnecessary for this replay.
The new all-profile exclusion is native and mathematical. The
earlier Lean results for narrower statements do not certify
this computation.
