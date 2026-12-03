# Minimum loss three in every shortest repair

This preliminary report concerns the samples preceding the [full computation](README.md). It is independent of the direction profile. The full $D=53$ problem and the minimum-loss-three branch are both open in this pilot. The density part uses the published phase 80 connected-branch necessary tests and their earlier inputs. There is no new Lean claim.

Assume the shortest edit words have size 15. Choose the minimum loss over all edited edges of **all** shortest words. If this minimum is three, every edited edge in every tie has loss at least three. At size 15 the sum of losses is $52-2f_3$, where $f_3$ counts squares with exactly three edits. Indeed squares with 2, 3 and 4 edits contribute 2, 0 and 4 to the sum and 2, 2 and 4 to twice the cancellation. Thus $f_3\le3$.

The [peeling thresholds](README.md) are used along a chain of minimum-loss removals. A remaining edge can lose at most one per removal because two edges share at most one square. The minimum at size 14 is therefore at least two and that at size 13 at least one. Hence the cancellation at size 13 is at most 21, and from size 12 down at most 20. For each insertion at size $i$, its loss is the minimum at that size and equals the increment of cancellation. It must therefore be at least the maximum of zero, $i-12$, and the difference between the next threshold and the current cancellation.

If any present edge has loss below the required new minimum, the inserted edge must share an odd-count square with it. This limits the search to 21 cofacial neighbors. All other required loss increments are checked. The lookahead repeats this forced step before normalizing the shape, stopping successfully whenever there is no forced edge. It rejects only if no continuation meets these necessary tests. Unused-axis symmetry and the last-stage direction and cut tests come from the earlier code. The larger pool in the earlier final step sometimes yields duplicate placements.

## Exact tied-word test

The symmetric difference of two words with the same square parities is a cut. Indeed integrate its bits from one fixed origin along a path. Adjacent distinct direction swaps preserve the sum modulo two by square parity and equal consecutive steps cancel. The resulting function on vertices is well-defined and its cut is the difference. At most 30 edges can change if the alternative has size at most 15.

The smaller shore of such a cut has at most five vertices. A shore of size $t$ has at most $t\log_2(t)/2$ internal edges, by splitting in one direction, applying induction and bounding cross edges by the smaller part. The induction uses the binary entropy bound $H(p)\ge2p$ for $0\le p\le1/2$, from concavity. The external boundary hence has size at least $t(8-\log_2 t)$, greater than 30 at both endpoints of $[6,128]$ and concave throughout.

For a connected shore $S$, half the change in word length is

$$
\sum_{x\in S}(4-\deg_W x) - |E(S)| +2|W\cap E(S)|.
$$

A minimum-cardinality shortening shore cannot contain an untouched vertex, because removing it decreases this expression by $4-\deg_S x\ge0$. When there is no shortening shore, a tied shore containing an untouched vertex would require four neighbors there. A five-vertex star has boundary 32, impossible. Changes across distinct connected components add. A strict shortening therefore has a connected witness, and absent any shortening all components of a tied cut tie individually. Thus it suffices to check all connected subsets of at most five incident vertices. The newly edited edge's loss is seven minus its number of incident defect squares, independent of which representative contains it. If a tied cut exposes an edge of loss below three, the syndrome belongs to another branch. Such a transfer is **not** an exclusion of the syndrome.

## Cost and counts

With Linux or WSL, Python 3.10+ and g++ C++20, run the following here.

~~~sh
python3 -B replay.py
python3 -B tie.py
python3 -B density.py
python3 -B density.py --more
~~~

The first command regenerates only fixed samples. In [pilot.json](pilot.json) the growth rows give the size, prefix count, number of forced pivots, insertions reaching canonicalization, and distinct resulting shapes. Final rows give kept shapes, strict shortenings and transfers. The older reference uses its original columns. The entire first driver took 22.85 CPU seconds, peak child RSS 167,584 KiB. Modulo 1000 at residue zero, lookahead used 0.548 CPU seconds and reproduced the 1,956 classes of the reference byte for byte before the tied-word test. It transferred 120 to smaller loss. [tie.py](tie.py) additionally checks two concrete controls by toggling entire physical stars for every subset of up to five incident vertices, including disconnected subsets.

Modulo 100 at residues 0, 33, 67 the numbers kept were 15,756, 4,669 and 13,582 in 10.056 total CPU seconds, giving 26,941 after deduplication. Extending the sample mean to 100 independent runs suggests roughly 335 CPU seconds and 1.13 million words counting repeats. Neither figure is a bound. Many final shapes have more than one ancestral prefix, and sizes vary sharply across residues.

An 80-row initial density sample took 4.71 CPU seconds including compilation. On **all 1,836** retained shapes of the modulus-1000 residue-zero sample, the successive role counts were 287,778, 1,176, 1 and 0 at marking, local depth 6, field depth 18 and field depth 30. [more.json](more.json) identifies the single input requiring the last pass. These stages took 2.655 CPU seconds combined, 8.108 including upstream geometry and compilation. Multiplying the measured rate per shape by 1.13 million suggests approximately 1,640 CPU seconds before deduplication. Hard instances may demand additional tests. A full run would first merge the geometric shards, then re-estimate the density cost. No full run was started.

