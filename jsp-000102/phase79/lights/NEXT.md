# Excluding the five-site tie

The two physical kernels [altmarks.cpp](altmarks.cpp) and [local.cpp](local.cpp) are included verbatim here. No phase 49 software or data are required. References to phases 37, 38 and 49 below identify historical evidence in the research archive, which may be absent from a public checkout. The [prior-results note](../../phase77/prior/README.md) describes the status of those inputs. This replay does not rebuild the earlier exclusions.

For a hypothetical square-free 683-edge graph of profile $(88,85^7)$, the sum of the eight horizontal distances is at least **86**. If a triple sums to 30, the total is at least **87**. These conclusions refine [the 85 bound](README.md). They additionally use a native certificate computation.

## Equality supports across all profiles

In any triple summing to 30, the full distance is 15. If a distance vanishes, the zero-case proof of the [three-cut threshold](../../phase78/triangle/README.md) gives a full repair on that axis alone, with the two others costing 15 each. Thus the eight-direction sum is then at least 105. For positive distances use that proof's colored pivot set, with $s$ sites. Necessarily $E_5\ge s$ and $30\ge7s-2E(s)$. These leave only $s=0,4,5,6$. In the last case $E_5\ge6$ implies connectivity in common directions. Thus each distinguished edge has at most one colored endpoint. On each common boundary edge, $L$ exceeds the base full edit count by one. Other edges contribute nonnegatively to the difference by the edge prices in the three-cut proof. Hence $30\ge15+5s-2E_5\ge31$, impossible.

When $s=4,5$, the [equality proof](README.md) for the four gauges applies verbatim. It uses only $L=30$, $\tau=15$ and $E_5=s$ at this step. There are $2s$ edits along distinguished directions at the colored sites, one in each nonowner direction. The $s$ common edits comprise all different-color internal edges and some boundary edges. No other internal or external common edges are edited. The remaining $15-3s$ edits are along distinguished axes and do not touch the colored sites. Let $B_i$ count those along cut axis $i$. As the switched full repair for $i$ is also shortest, and has $s+B_i$ edits along $i$, we have $d_i=15-s-B_i$. In particular the five-site case requires all three distances to be 10.

### Native elimination of five sites

By cube isometry the distinguished axes are 5,6,7 and the square with its pendant point is $F=\{0,1,2,3,4\}$ on the common axes. Label colors in order of first appearance. This uses only permutation of distinguished axes. Let $f_i$ count color $i$ and $h_i$ count internal edges with at least one endpoint of that color. Equality of the base and the switched distances implies exactly $2f_i-h_i$ edited common boundary edges at sites of color $i$. Indeed the cut length is $8f_i$ minus twice the same-color internal count. Half the cut must be edited, and the distinguished and different-color internal edits are already prescribed.

[fives.py](fives.py) takes every combination of the required numbers from the corresponding physical edges. There are 5,569 supports before density screening. The number of even squares of the target is determined by the boundary word of the support. The default pass uses the [earlier $D\ge53$ exclusion](../../phase77/prior/46.md), leaving 1,726 supports. There is also a pass without that exclusion.

[replay.py](replay.py) reuses the two [stage 49 physical programs](../prior/49.md), changing only two sanity checks in a temporary copy. It uses the [nine-empty-square result](../prior/37.md) and the [four-edge cover obstruction](../prior/38.md). The number $r$ of deletions from the fully odd source belongs to $\{5,6,7\}$. Indeed the deletions cover empty squares, and the source of size $668+2r$ has nonnegative degree charge $44-6r$. Its parity shores have equal charge $22-3r$ by counting wedges of odd squares on each shore. The union has $683+r$ edges, no empty squares, and therefore $1+3r+Q_U+O_U$ full squares. Full squares require a deletion and an odd number of additions. Possible empty squares avoid all additions and meet an odd number of deletions.

The first program checks the two capacity thresholds and the four-cover obstruction for these possible empty squares. The second enumerates statuses of the potential full squares and propagates source parity with vertex spins, square constraints and degree budgets. The parameter 20 caps the subsequent physical decisions. Reaching the cap without contradiction would retain the case. Both runs retained zero cases. The wider sanity bounds allow any of the generated words, all of which have at least 41 defects. Full union candidates number at most $(105-D)/2$ since each involves at least two switches.

| Minimum even squares | Supports | Passing counts | Passing cover | Supports then | Physical nodes | Retained |
|---|---:|---:|---:|---:|---:|---:|
| 53 | 1,726 | 194,720 | 194,172 | 1,712 | 834,236 | 0 |
| No cutoff | 5,569 | 2,409,747 | 2,337,549 | 5,555 | 20,211,742 | 0 |

The second run removes the dependence on $D\ge53$ but shares the physical programs and the two empty-square results. This finite exclusion holds in every profile.

## Projecting a shortest repair

For any full repair with $n$ edits, of which $n_l$ lie on axis $l$, we always have $d_l\le n-n_l$ by restriction. Summing a shortest repair gives $\sum d_i\le7\tau$, hence 105 when $\tau=15$. There is also a stringent condition on untouched axes.

Suppose a shortest repair has 15 edits $W$ and none on axis $l$. If $d_l\le11$, the difference of its horizontal restriction and an optimal horizontal repair is a cut on each seven-cube, of combined length at most 26. By the induced-edge table from the three-cut proof, extended by the same recurrence, the total size $t$ of their smaller sides is at most five. Indeed $7u-2E(u)>26$ for $6\le u\le64$ and $7u-2E(u)\ge5u$ for $0\le u\le5$. Write $S$ for the union of these smaller sides, $e$ for their total number of induced horizontal edges and $a$ for the number of horizontal cut edges in $W$. The saving $2a-7t+2e$ is at least four and at most $|\partial_l S|\le t$ by full optimality. Thus either $t=4$, $a+e=16$ or $t=5$, $a=15$, $e=5$. Any full optimum has at most four edits incident at any one vertex, since switching a vertex costs eight.

## Four colored sites

Here the square $F$ has twelve edits touching it, including eight distinguished spokes. Every exterior vertex has at most one neighbor in $F$. We first consider configurations in which the three exterior distinguished edits repeat an axis. A single exterior site can then meet at most two of them. On an untouched common axis $l$ a shortening to $d_l\le11$ requires the small cut above.

For $t=4$, let $z=|S\cap F|$.

* For $z\le1$, at most $4z+(4-z)+3\le10$ cut edits are available.
* For $z=2$ at opposite sites, $e\le2$. Indeed there is no common neighbor outside the square, and a three-edge path between them is impossible by parity. At most $8+2+3=13$ edits can be hit. For adjacent sites they contribute at most seven cut edits together. If their connecting edge is edited, at most six remain. Otherwise full optimality on this pair bounds their combined incident edit count by seven. Thus at most $7+2+3=12$ are available. This requires $e=4$, making $S$ a square. Both exterior sites are then adjacent to the selected sites of $F$, so cannot supply additional boundary edits touching $F$.
* For $z=3$, at most ten core edits touch the three chosen vertices because the omitted vertex has two distinguished spokes. The exterior site supplies at most one further core edit and at most two exterior edits. If $e=3$ it must neighbor a chosen site and cannot supply the further core edit. Thus $a+e\le15$.
* For $z=4$, all twelve core edits would have to leave $F$ and $e=4$. This is impossible if some internal edge is edited or if $l$ spans the square.

For $t=5$, meeting all edits forces at least three sites of $F$ into $S$, since two distinct exterior endpoints are needed for each omitted site's two spokes. If three sites are in $S$, its two exterior sites are forced to be the omitted site's spoke endpoints. They are not adjacent to each other or to the three, contradicting $e=5$. Four sites leave just one exterior site, unable to cover three exterior edits.

Therefore every untouched common axis has $d_l\ge12$ for a multicolored square. For a monochromatic square both axes spanning the square are untouched and both have $d_l\ge12$.

The distinct-axis case for the three exterior edits means all $B_i=1$, hence all three distances are ten. The earlier proof rules out three lights with $s=4$. For two lights and a heavy axis the pivot sizes must be $2,3,3$ (the light-pair size four is also excluded there). The color sizes are one, one and two. Common edits have even counts on the five common light axes, since their total is four and their parities agree. In each square direction the internal edges are the only possible common edits, so both or neither must be edited. The three colors require all four internal edges to change. Thus three common axes are untouched. In the previous exclusion only the $z=3$ case and the last $t=5$ case used repetition of an exterior axis. With three square sites exactly two internal edges leave those sites, so at most $6+2+1+3=12$ cut edits are available. With $t=5$ and all four sites, internal edges are not cut. Each of these three untouched axes therefore costs at least 12.

## Completed total bound

Any triple of distance ten must use the heavy direction and have $s=4$. Zero pivots for such a triple would force a light repair to spend at least five on each of the other cuts, leaving nothing for its remaining mandatory light-column edits. Hence at least three of the other distances are 12 or larger. By [the preceding four-axis exclusion](README.md) the two remaining distances are at least 11. The total is then at least 88.

If the smallest three sum to at least 31, the third is at least 11, giving 86 immediately. If they sum to 30 and the third is at least 12, the total is at least 90. Otherwise, apart from the three tens, they are 8,11,11 or 9,10,11. Suppose the total is at most 86. At most one cost exceeds 11. No mixed triple summing to 30 can have $s=4$. In the multicolored case the five common light columns have even edit counts summing to four, so at least three untouched axes would cost at least 12. The monochromatic case gives two such axes.

If the heavy direction is among the two smallest fixed cuts, choose each available third light cut of cost 11. Each triple must then have zero pivots, so the fixed heavy repair spends at least four edits along each third cut. At least four choices exist, exceeding the heavy repair's budget.

Otherwise use light triples. Their common axes have mixed parities, ruling out zero pivots, which would give a full repair changing only the three distinguished axes by gauge-price equality. Hence $s=4$. The four common edits must be one on each of the four common light axes by parity. The square uses at least one light axis, which therefore has exactly one edited internal edge. It cannot have a single different-color edge on the whole cycle. Thus both square axes are light, with one different-color edge apiece, so the color sizes are $3,1,0$. The base full labelling has all columns even. On each distinguished light column $i$ its edit count $4-f_i+B_i$ is therefore odd. Moreover $T_{ij}=B_j+f_k$ for the third cut $k$, since switching $F_i$ removes its spokes along $j$.

For costs 8,11,11 the unique cost-eight axis has color size zero. For every pair of cost-eleven light axes its two corresponding edit counts must be 1 and 3. This is impossible on three or more partners.

For costs $9_i,10_j,11_k$, color $j$ is absent and $f_i,f_k$ are 1 and 3 in some order. Since $T_{ji}=2+f_k$ is fixed across the at least four choices of light $k$, $f_i$ is also fixed. Then $T_{jk}=f_i$ forces $f_i=1$. The unique color-$i$ site is the fixed pivot $P_{ij}$. At this site $R_j$ has exactly three edits, two internal and one along $k$, since the two distinguished spokes of the full repair lie along $j$ and $k$ and the singleton already has four incident full edits. Each choice of $k$ forces a different such edit at the same site, impossible. This proves the stronger total for triples summing to 30.

## Check commands

    lean -j1 Lights79.lean
    python3 -B replay.py
    python3 -B replay.py --all-defects

Lean 4.19.0 checks the projected numerical bounds, size-four/five tie arithmetic and the aggregate conclusions 85 and 86 from explicit hypotheses. The geometry, input-generation coverage and strengthening to 87 for a tied triple are paper arguments. The native computations use Linux or WSL, a C++20 compiler and Python 3.10 or later. The default replay took 3.39 CPU seconds including compilation, peak 125,900 KiB. The no-cutoff run with the same two kernels took 75.13 child CPU seconds. The latter timing excludes Python overhead. No computation used a GPU.
