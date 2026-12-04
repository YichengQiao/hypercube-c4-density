# Distance at least seventeen from every optimal all-odd source

**Computer-assisted result.** A four-cycle-free 683-edge graph $G$ on the eight-cube must differ from every all-odd 682-edge graph $H$ in **at least 17** edges. No catalogue of optimal sources or direction profile is assumed. This leaves smaller all-odd sources and the existence of a 683-edge graph open.

We prove that distance 15 implies at most 55 even squares. The distance conclusion then follows from the [prior lower bounds of 15 on distance](../../phase77/prior/39.md) and [57 on even squares](../../phase84/README.md), and odd parity of the distance. These prior large computations are outside the present replay. We also use [Theorem 3 of phase 88](../../phase88/paper.pdf), excluding four parallel additions supported by one deletion. See [the ring proof and its Lean boundary](../../phase88/ring/README.md). The proof below does not require the phase 88 zero-allowance refutations.

## A price for each square

Use $A=G\setminus H$, $M=H\setminus G$, $U=G\cup H$. At distance 15 their sizes are 8, 7, 690. All-odd means one or three edges on each square. Every four-cycle of the cube is a coordinate square. Write $D$ for the number of even squares in $G$, and sum $q(d)=(d-5)(d-6)/2$ over vertices to define $Q$. We assume $D\ge57$.

On square $s$, let $h,a,m$ be its counts from $H,A,M$, and $F_s,O_s$ its full and opposite-only indicators in $U$. The sum of selected corners over the nonempty union squares is both $\sum_v\binom{d_U(v)}2$ and $\sum_s(h+a-1+F_s-O_s)$. Since $\binom d2=q(d)+5d-15$, this gives $F(U)=22+Q(U)+O(U)$. Each full square has at least one addition and one deletion. Thus the following prices are nonnegative.
$$
 c_s=\lfloor(a+m)/2\rfloor+O_s-F_s,\qquad
 Q(U)+\sum_s c_s=(105-D)/2-22=L\le2.
$$
Here each switch occurs seven times and precisely $D$ squares have an odd number of switches.

A square costs at least one if it carries two or more additions. A full such square must have three additions and one deletion. A square with a single source edge, an addition and a deletion also costs at least one. If an addition has both transverse source arms missing, the original square has just the source edge opposite that addition. With only one addition this costs at least one by $O_s=1$. Such a double absence can occur for at most one addition on the square, since the opposite of the sole source edge is unique. These are alternative reasons for a single charge (`Payer89.square_cost`).

The corner identity gives $Q(H)=2$. Each bipartition class has degree sum 682 and the same corner sum, since each three-edge square has one corner on each side. Hence each side has exactly one exceptional vertex of degree 4 or 7, with all other degrees 5 or 6. A union degree of 8 costs three and is impossible. Flipping all edges at a degree-4 vertex gives another all-odd 682-edge source. Its opposite side again has charge one. Thus among the selected neighbors of the original degree-4 vertex having degree at most 5 and the unselected neighbors having degree at least 6, there is at most one vertex altogether. A selected neighbor of degree 4 or an unselected neighbor of degree 7 is impossible.

A **blocker** of an addition is a square with the other three edges in $H$. It needs a deleted source edge as a payer. By oddness, both transverse arms are present precisely on blockers. For an addition $xy$, if $n_{xy}$ counts double absences, the blocker count is
$$b_{xy}=d_H(x)+d_H(y)-7+n_{xy}\ge3-[d_H(x)=4]-[d_H(y)=4]\ge1.$$
Each deletion must be the sole deletion on at least two full union squares. Otherwise restore it and remove one addition, chosen to break the only newly full square if any. This contradicts the distance-15 lower bound. At most four switches lie at any vertex, since flipping its star in $H$ would otherwise shorten the distance.

## Four marked squares

Since $22>7\cdot3$, choose a deletion on at least four full squares and mark any four. Send that deletion to $0,1$ on axis zero, using translation and a coordinate permutation. A marked square has a single addition or three. Let $s$ count triples, $l,r$ count the singletons at the two endpoints with $r\le l$ after interchanging endpoints. All other singletons are parallel translates. The distinct triple squares and distinct pairs of lateral additions at each endpoint cost at least
$$s+\binom{l+s}2+\binom{r+s}2\le2.$$
The pair squares use two transverse directions and the two endpoint families are disjoint. Permute transverse axes to put the four marked squares in order left, right, parallel, triple. See `Payer89.motifs`.

The four-parallel case is excluded by the cited theorem. Three small DRAT refutations exclude both possible triple cases and $l=r=2$. Two supplementary refutations at $L\le1$ exclude $l=2$. The main computation keeps all four remaining singleton patterns throughout $L\le2$.

[`boards.py`](boards.py) uses the [physical indexing and odd spin representation](../../phase88/zero/README.md) from phase 88. One spin per vertex suffices because a labeling of even parity around every square is a vertex difference, by commuting steps and cancelling reversals along paths. We enforce the stated source degree conditions and the degree-4 flip test. For the local formulas, include only the marked additions in the union, and impose only the monotone upper degree fee for degree 7. A vertex that stays at degree 4 locally may still receive an unmarked addition. Charge marked double absences and multiple marked additions once per square. Require each full local union square to contain a selected payer. A true graph extends to the first five formulas by using all seven actual deletions. Unary counters can be set to the prefix thresholds of their inputs.

With four singleton marks there is no square containing three marked additions. The four marked edges have only same-end lateral pairs cofacial. Hence every full square in the local union is an original blocker of a marked addition. In each of the four patterns an additional refutation shows that the anchor plus any three other deletions cannot pay all these blockers. This applies even to a subset of the true deletions, since only the local union must be covered. Four supplementary positive controls each realize a 682-edge odd graph and four marked additions with the anchor plus **four** other payers, giving free 681-edge targets. They verify the local cap is sharp.

The filename digits encode $L,l,r,s$, a local/global selector (all certificates use local 0), and an optional cap on non-anchor payers (default 6). No global pilot status is used.

## From blocker masks to all physical changes

1. [`stars.hpp`](stars.hpp) lists the two seven-arm source words at each marked addition. It keeps their common present arms as the exact blocker mask and counts double absences, high union degrees and degree-4 endpoints. A shared endpoint is charged once. A marked endpoint has source degree at most 6. Recover spins on the two closed stars with spin zero at vertex 0, which lies in every such neighborhood. Check known source bits there. [`patterns.cpp`](patterns.cpp) joins the four tables on shared spins. Spins no longer used may be forgotten. Omit the four anchor blockers, already paid. Each candidate payer touching $k$ demanded blockers can save at most $\max(0,k-1)$ deletions relative to one per blocker. Even summing these savings over *all* pool slots must leave a lower bound of at most six, also on every prefix. Retain the least blocker mask under permutations within the left, right, parallel and unused groups. The actual graph can be relabeled by the same permutation.
2. [`seeds.cpp`](seeds.cpp) picks the first unpaid blocker and tries each of its three source edges. An inclusion-minimal cover contained in the true deletions exists. Every member has an exclusively paid blocker, also in any prefix containing that member. Hence the recursion may insist on this property at each step (`Payer89.seed`). A selected payer hitting a marked non-blocker costs one as above. The mask counts only squares with a single mark, so there is no repeated charge. The four cap-three refutations justify skipping seeds shorter than four. At most two deletions remain to locate.
3. Let $S$ be the anchor, the seed and any later chosen deletions, with $T=M\setminus S$ nonempty. Restoring $S$ requires removing at least $|S|+1$ additions to prevent full squares. Otherwise remove exactly $|S|$ by padding arbitrarily, giving a closer free 683-edge graph. Thus the additions on squares made full by restoring $S$ number at least $|S|+1$. Similarly for $T$ we may count only **unmarked** additions. Any singleton marked blocker was already hit in $S$, and a triple cannot be entirely marked. Since $|A|=|S|+|T|+1$, the two lists overlap (`Payer89.crossing`). Some unmarked addition is cofacial both with a deletion already placed and with a next deletion in $T$. This proves coverage at every extension in [`complete.hpp`](complete.hpp).
4. Every extra addition needs at least one blocker. A marked edge with fewer than three blockers reserves at least the deficit in low-degree endpoints. A disjoint extra edge cannot reuse these endpoints. Two disjoint deficient marked edges reserve both exceptional sites. Each remaining deletion can reach at most one blocker of a given addition. A square carrying a marked addition cannot be an original blocker of an unmarked one. These facts give the minimum incidence checks. Sort the extras by decreasing number of touched squares outside the marked hits to bound possible full squares. At least 22 are needed. Every full square contains a deletion and an odd number of additions. A marked non-blocker can be full only with three additions. Each square with at least two deletions or with both roles uses at least one cancellation. Check these bounds, the private-square counts, and the total cancellation again on the complete word. The sum of positive blocker deficits is at most two plus twice the number of squares carrying multiple additions. Indeed each reuse of a low endpoint is bounded by an incident pair, and even a triple has only two incident pairs.
5. [`field.cpp`](field.cpp) pins the switched bits of $H$ in a union-find structure with parity. It tries all subsets of potential full squares of size at least 22. A mixed two-switch square has equal remaining bits. Larger potential full squares are forced full by source parity. On touched squares enumerate the eight possible odd source patterns, propagate forced bits, and bound opposite union pairs and empty-minus-opposite target squares. Untouched squares stay odd. The same corner identity gives $Z(G)-O(G)=1+Q(G)$. Bound the degree charges independently on each unsettled star for all three graphs and use [`Signed88.field`](../../phase88/Signed88.lean) and the blocker-count identity. The two final cases each need just one binary split. This checker uses the parity of *higher* address bits as its reference. Either reference has the same odd-square property.

## Counts and reproduction

| $lr$ | Blocker masks | Physical rows at 57 | At 59 | At 61 | After propagation | After one split |
|---|---:|---:|---:|---:|---:|---:|
| 10 | 646 | 6,489 | 4,273 | 478 | 0 | 0 |
| 11 | 5,765 | 88,015 | 58,992 | 7,402 | 0 | 0 |
| 20 | 1,604 | 26,256 | 8,895 | 0 | 0 | 0 |
| 21 | 5,830 | 31,964 | 14,856 | 0 | 2 | 0 |

The 247,620 rows are ordered, potentially repeated candidates. Each has $D$, seven deletions and eight additions, coded as eight times the lower endpoint plus the direction. The [receipt](verified.json) gives stream hashes, counts, both retry rows and timings. The [independent terminal check](../words/) uses the same physical rows. The improved generator reproduced the original four streams byte for byte.

From this directory on Linux/WSL use Python 3.10+, GCC and C++20 g++. Lean uses only Std in 4.19.0.

~~~sh
python3 -B control.py
python3 -B verify.py
lean Payer89.lean
~~~

`verify.py --emit DIRECTORY` additionally writes the four uncompressed streams. Verification builds temporary executables and needs [`drat-trim.c`](../../../proof/q6_recheck/drat-trim.c) and [`model.py`](../../phase88/zero/model.py). The phase 37 star search and phase 88 field propagation were adapted into this directory. The old phase 37 programs and separate source catalogues are unnecessary. Only optional rediscovery uses python-sat 1.9.dev25 with Glucose4. From a disposable copy run `python3 -B test.py LABEL 30` per certificate to request a 30-second interrupt, or `python3 -B control.py --record` for positive controls. Recording replaces the corresponding archive.

All nine refutations (3,195,150 compressed bytes) passed native C checks on creation and in the complete replay. Generation and initial C checks totaled 13.26 CPU seconds. The full regeneration and verification took 104.27 CPU seconds, with peak child RSS 147,092 KiB. Separate positive replay took 0.82 CPU seconds. Four exploratory global runs returned UNKNOWN after requested eight-second interrupts. An earlier implementation hit its 80-second cap on pattern 21. Its partial output was discarded. These exploratory runs contribute no evidence.

The four printed Lean theorems use only `propext`, `Classical.choice` and `Quot.sound`. They check general counting, minimal-cover traversal and the overlap implication. The physical reductions, satisfaction of the local CNFs by any hypothetical graph, native enumeration, prior distance and even-square bounds, and the combination into the distance-17 result have no end-to-end Lean proof here.
