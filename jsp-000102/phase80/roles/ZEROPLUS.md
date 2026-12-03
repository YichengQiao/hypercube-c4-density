# A shortest repair of length 15 in three columns

Under the hypotheses of [ZERO](ZERO.md), every outside axis has horizontal cost at least **13**, and the five outside costs sum to at least **68**. Thus a triple summing to 30 forces the eight costs to sum to at least **98**. We additionally invoke the four-edge obstruction to covering all empty squares. The conclusions here use a finite native program and paper arguments. There is no Lean verification of this calculation.

## The remaining saving of three

The classification in ZERO is sufficient. For 14 exits normalize the five-site set to $F=\{0,1,2,3,4\}$ and the three edited axes to $J=\{5,6,7\}$. The missing exit can lie at $0,1,3,4$ since the square reflections exchange 1 and 2. It can point along axis 5. The last edit can be any exterior edge along $J$. It touches no site of $F$ since all exits are counted and all internal edges are transverse.

[ztest.py](ztest.py) recomputes the number of squares with odd edit count. This is the number $D$ of squares of even target parity. Of the choices with $D\ge53$, none misses the exit at 4. Among the 1,020 surviving supports, the exterior edit appears in zero squares touching $F$ in 900 supports, and one in 120 supports. In particular we may add just one to any upper bound on full union squares attributed to pairs of oppositely marked core edits.

[zero.cpp](zero.cpp) tests all assignments on the 35 edges touching $F$. It uses the same elementary union and source inequalities as the [four-site test](../../phase79/lights/STARS.md), with the following changes. We must test both roles $t=0,1$ of the exterior edit. Let $w$ be the 14 exits toggled by the cut of any subset of $F$, and let $M$ be the set of missing target edges in the 35 positions. Then
$$r=t+|w\cap M|,\qquad |H|=682+2r-|w|.$$
The source is fully odd and the union nonempty on each square. Hence $r\ge5$, $|H|\le682$, each parity shore has source degree charge $(2048-3|H|)/2$, and the full-minus-opposite count of the union is $1+3r$ plus its degree charge.

To enumerate $M$, choose a gauge covering some as yet unassigned bits until none remain, looping over every extension to the newly covered bits. Reject violations of the source size and deletion bounds, or of oddness on squares having all four bits assigned. On every square, a full union requires a deletion and an odd number of additions. Count all candidates using the local edited bits of this gauge, plus one to cover the exterior edit. No exterior-only square can be full since there is just one such edit. Subtract the union degree charge of the sites with eight assigned bits and require the result to be at least $1+3r$.

When all bits are assigned, for each gauge additionally check both source shore charges. Account exactly for squares with three or four local edges. A fourth nonlocal edge in such a square would be parallel to an interior edge of $F$ and lies outside $J$, so its bit follows by source oddness. Test target square freeness there. Bound the remaining full squares by the number of mixed-role pairs of local edits on two-local-edge squares, plus one. The extra one covers every feasible location of the exterior edit. Discarding all other opposite-square costs only relaxes this test.

Among assignments passing preliminary checks in several gauges, the full-state checks admit 1,178 in the base gauge and none simultaneously in all 32 gauges. This eliminates every 14-exit case. Thus an untouched axis can save at most two.

## Witnesses for a saving of two

Continue with the symbols of ZERO. A saving of exactly two forces even $t\le6$ and $a+e=1+7t/2$. The bounds there leave precisely
$$(t,e,a)=(4,3,12),(4,4,11),(6,7,15).$$
In each case the horizontal witness is connected by the induced-edge bound. It lies in one level of the cut and all its internal edges are transverse to $J$. For four sites, even one internal $J$ edge would consume two incidence slots. For six sites every spanned direction has at least two edges. Indeed splitting into parts of sizes $1+5$ supports at most six edges, and for $2+4$ or $3+3$ the two parts together support at most five edges. Two internal $J$ edges consume four slots, leaving at most 14 available. Thus the witness is in a common $J$-slice. Call the complementary five-bit coordinate of a vertex its address. Each edit has a unique address.

Suppose first that a four-site square witnesses a saving of two. Consider either axis $m$ of the square. No saving of two on $m$ is possible. A second witness of size four must share at least seven of the eleven exits of the first, hence at least three of its addresses, whereas each $m$-level contains only two. A witness of size six would force all edits into just one $m$-level.

In fact a saving of **one** on $m$ is also impossible. The minority sizes still sum to at most six because the boundary bound is now 29, the minimum for each size from 7 to 64 exceeds 29, and $7\cdot14/3>29$. The odd sizes and $2(a+e)=7t+1$ leave $(3,2,9)$ or $(5,e,18-e)$ with $3\le e\le5$.

* Three sites form a fully used transverse path. They share at least five exits of the original square. Hence they have the same $J$ coordinates as the square, since different slices share at most one exit per address. They share two square sites and the third lies outside, adjacent to the square. Together they give the excluded 14-exit square with a pendant. There exists an untouched cut outside the span of these five sites.
* For $e=5$ the witness is connected and needs at least nine shared exits. One $m$-level can provide at most six.
* For $e=4$ it needs at least ten shared exits, hence all four addresses. A connected witness cannot do this. A disconnected five-site witness with four links must consist of a square and an isolated point. These can cover at most three of the required addresses, since the square lies in one $m$-level.
* For $e=3$ all fifteen exits are used, three per site. They cover all eleven original exits. At the address with only two square exits, the original site cannot be a fully used center. The two exits must be covered by their distinct other endpoints. The other three addresses therefore get just one center each, which must be the original site to cover three exits. These last three centers span at most two edges. Neither of the first two is adjacent to these three or to the other of the first two.

Thus the two axes cost 15 each, giving outside sum at least 69.

Now suppose there is a four-site tree witness but no square witness for saving two. Its three links span three axes since a two-axis cube on four vertices would be a square. All twelve exits are used. A distinct tree witness shares at least nine exits, hence is in the same $J$-slice and shares at least three sites. The five sites together then have fifteen exits and at least four interior links, impossible by the budget $15+3e\ge27$ in ZERO. None of the three tree axes can save two via the same tree or a six-site witness, since the edits occupy both levels. This gives sum at least 68.

Finally if there are only six-site witnesses, one of them covers all fifteen edits on at least five distinct addresses. At least three address bits vary, and none of those three axes can save two. If there are no witnesses for saving two the sum is at least 70.

## Replay

Run `python3 -B ztest.py` under Linux or WSL with a C++20 g++ compiler. The two source files are sufficient. [zero.json](zero.json) records rows indexed by missing site and exterior role, followed by complete-state count, base survivors, and all-gauge survivors. The replay took 1.064 CPU seconds including compilation, peak 130,152 KiB. An exploratory run of the single-gauge propagation failed to exclude every case in about 45 seconds, and an early version of the new enumeration reached a state-count guard. Neither pilot enters the proof. The final calculation makes no unresolved cutoff or assumption on the physical locations of the other graph edges.
