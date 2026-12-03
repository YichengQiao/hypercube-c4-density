# Three-edge facets at nine crossing defects

This calculation concerns any square-free 683-edge graph $G$ on $Q_8$ with 55 even-occupancy squares, whose least number of such squares using a given axis is nine. We test the case where a horizontal facet of **any** minimizing axis admits a three-edge repair to odd square parity. No directional quotas or restrictions on the two vertex shores are used.

The upstream inputs are the universal distance floor 15 for any square-free 683-edge graph, at least nine empty squares and no four-edge transversal of the empty squares, as in [the eleven-crossing proof](../../phase83/top/ELEVEN.md), and [positive cancellation loss](../../phase83/pair/README.md) in **every** shortest 15-edge chart at 55 defects. The general distance *upper* bound is unnecessary here. The three-edge facet itself gives an upper bound of 15.

**Result.** Such a facet is impossible. The native test rejects all 1,098,509 retained defect classes. The conclusion holds for every minimizing axis simultaneously.

## Short proof of coverage

Choose the indicated axis as vertical. Identify the two layers with the same labelled $Q_7$. Denote the three-edge word by $A$ and the nine crossing defects by their horizontal slots $P$. The horizontal word $C=A\triangle P$ repairs the opposite layer by parity on each three-cube. The two horizontal words together repair all squares. Their sizes thus sum to at least 15, so $|C|=12$ and $A\subseteq C$. Moreover $A$ is shortest on its layer, since a word shorter than three there would similarly give fewer than 15 edits. Its horizontal defect count $a$ is one of $12,14,16,18$, because the three edges have 18 incidences and each pair cancels at most one pair of incidences. The other defect count is $46-a$.

Take a shortest word $B$ on the other layer. The difference $C\triangle B$ is a vertex cut $R=\partial S$ in $Q_7$, by integrating its zero square parities along paths. Take the smaller shore $S$. Write $l=|B|,s=|S|, m=|B\cap R|$. The words $A,B$ with the vertical edges at $S$ also repair, so $l+s\ge12$. Also

$$l\le12,\qquad l+|R|=12+2m,\qquad m\le\min(l,3s).$$

A vertex incident to four edits in $B$ would give an improving star cut. Hence the last bound. In particular $|R|\le24$. The cube edge-isoperimetric lower bound $7s-2\sum_{j<s}\operatorname{popcount}(j)$ is at least 25 on $5\le s\le64$. Combining it with $|R|\le7s$ and $|R|\equiv s\pmod2$ gives the entire list.

| $l$ | $s$ | possible $|R|$ |
|---:|---:|---|
| 8 | 4 | 20 |
| 9 | 3 | 17, 19, 21 |
| 10 | 2 | 12, 14 |
| 10 | 4 | 20, 22 |
| 11 | 1 | 7 |
| 11 | 3 | 17, 19 |
| 12 | 0 | 0 |
| 12 | 2 | 12 |
| 12 | 4 | 20, 22, 24 |

`CopyThree84.coverage` proves the values $|C|=12$ and $|A\setminus C|=0$, the table and $l=8\Rightarrow m=8$ starting with three Boolean words on an arbitrary list of physical edge slots, the indicated crossing count, length bounds, coarse shore isoperimetry and $m\le3s$. The extraction of these hypotheses from $G$ and the native search are outside Lean. The file compiles with Lean 4.19.0 and `Arms83` and its dependencies on the Lean search path. Run `lean -j1 CopyThree84.lean`. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Relative placements

The driver independently builds the nine rows and checks that the shortest-word censuses at $(46-a,l)=(28,11),(28,12),(30,12)$ are empty. This reduces 36 rows to 28. The [phase 82 generation](../../phase82/radius/README.md) and [phase 83 minimum-loss variant](../../phase83/top/ELEVEN.md) cover all shortest words up to cube isometry. At $(34,8)$ we can replace the expensive generic census. The size-four shore of boundary 20 induces four edges, hence is a coordinate square. All eight edges of $B$ are in the boundary. Fixing the square at vertices 0 through 3, `shell.cpp` considers all eight-subsets of its twenty outgoing edges, retaining 31 representatives of cancellation seven. This list may overcover shortest words. The later placement of the shore is unrestricted by this choice of square.

For each $B$ and shore shape the inverse algorithm tries the possible placements of $S$. It retains only one representation per isometry class of $C$, since the pair $(A,C)$ determines the full defect set. In placing $A$, its three edges are precisely the three overlap anchors. Equivalently we can try each three-subset of $C$ and require it to be an image of a valid lower word. The code uses the anchored lower bank, including both orientations of its first edge and permutations of the remaining axes. It tests all minimum-axis inequalities. The sorted pretests and axis formulas are described [here](../../phase83/top/README.md). An incomplete word may be discarded if it admits an explicit cut shortening it to at most ten edits before adjoining $A$.

The copied word has length 15 and is therefore shortest. Each vertex with four incident edits gives another shortest word by switching its star. If any edge of the word or of such a tie has all seven incident squares defective, the earlier positive-loss theorem applies. This test uses the fact that switching any cut leaves the set of defective squares unchanged. The final keys identify the actual sets of 55 squares under coordinate permutations and translations. They transfer the unrestricted existence problem between graphs with isometric defect sets.

| $a$ | at minimum nine | after positive-loss checks | distinct chart keys | new defect keys |
|---:|---:|---:|---:|---:|
| 12 | 1,563,040 | 1,142,363 | 1,049,531 | 987,905 |
| 14 | 149,866 | 147,192 | 120,571 | 91,991 |
| 16 | 34,436 | 34,436 | 23,599 | 18,613 |
| 18 | 0 | 0 | 0 | 0 |

## Checking every possible target

For the chosen word $W$ representing the defects, the source $H=G\triangle W$ is all-odd. The [earlier propagation](../../phase83/top/ELEVEN.md) enumerates all deletion roles $M=H\setminus G\subseteq W$ with $r=|M|$ from five to seven. Write $N=W\setminus M$, $U=H\cup G$, and $q(d)=(d-5)(d-6)/2$. A full square of $U$ must meet $M$ and contain an odd number of additions. Let $f$ count all such possible squares, $L=f-1-3r$ and $K=22-3r$. The actual sum of $q$ in $U$ is at most $L$. Each shore of $H$ has sum $K$.

* Restore the target star at a touched vertex to its source values. This has gain $g=$ incident deletions minus incident additions. Any new full square contains a restored deletion and no remaining deletion or removed addition. Its two far edges contain exactly one addition by source oddness. For $g\ge0$, the set of these possible additions must have size greater than $g$. Otherwise delete them and enough further off-star additions to offset the gain. This padding is possible since $15-r>r$. The new graph is still square-free with 683 edges and has fewer than 15 differences from $H$.
* An addition $xy$ has at least $d_H(x)+d_H(y)-7$ transverse directions with both arms selected in $H$. Each gives a full square of $U$ by parity. Bound this number above by the count $b$ of candidates meeting the addition. For each of six triples of nonnegative integer weights $(h_0,h_1,u)$ compute the minimum of

$$\frac{12}{a_x}\{h_0 q(d_x)+u q(d_x+a_x)\}
+\frac{12}{a_y}\{h_1 q(d_y)+u q(d_y+a_y)\}$$

  over $0\le d_x\le8-a_x$, $0\le d_y\le8-a_y$, $d_x+d_y\le7+b$, with $x$ even, $y$ odd and $a_x,a_y$ the incident addition counts. They range from one to four, so all quotients are integral. Summing the minima over additions is at most $12((h_0+h_1)K+uL)$. The divisor compensates for repeated occurrences of the same vertex. Untouched vertices have nonnegative charge.
* Every deletion needs at least two private full squares, each containing no other deletion. If just two such candidates exist, both must be full. Branch on the remaining optional full squares. For each addition, the actual full squares where it is the sole addition are exactly the simultaneous selected arm directions, and both arms there have already been pinned. Everywhere else a selected arm forces its opposite absent. These tests and the resulting restricted degree intervals can reject an assignment before running the general propagation.

These optimizations use no assumed lower bound on individual axis counts. Cache tables in `speed.py` store the eight possible local odd words and reuse degree intervals for entirely unlinked vertices of the same shore. The field cutoff at depth 20 preserves any unresolved row, and a second cutoff at depth 55 does the same.

The test processed 74,725,730 marked cases and 82,583,787 propagation nodes. Five chart rows needed the second depth limit. No unresolved rows remain. The four density runs took 35.315, 560.753, 314.44 and 234.74 CPU seconds, respectively. The last two used the cache implementation. A separate cold rebuild reproduced all 21 seed-bank hashes and compared the two field implementations on every thousandth class (1,099 classes, 75,207 masks, 70,280 nodes) in 55.919 CPU seconds. These timings do not measure the full default replay as one job. The density inputs and per-stage outputs were checked in 440 successive blocks.

## Reproduction

With the adjacent phase 83 release and its dependencies, Linux/WSL, Python 3.10+ and GCC C++20 on x86-64 with POPCNT, run `python3 -B replay.py` in this directory. It regenerates all seeds, placements, defect keys, role masks and propagation results in a temporary directory. `python3 -B replay.py --summary` reads only the archived batch counts. The compressed ledger includes hashes of the seed banks, geometry streams and each block of input words, masks and decisions. These are native computations. The scalar and Boolean-word coverage lemma above is the extent of the Lean proof here.
