# Nine crossing defects with at least two vertical edits

Consider a square-free 683-edge eight-cube subgraph with 55 even squares, distance 15 to the fully odd graphs and minimum crossing count nine. On **each** minimizing axis a closest repair exists with at most one vertical edit. This conclusion is independent of the direction profile.

Use the [same notation and strict copying bound](../v7/README.md). Assume the smallest vertical count among closest repairs on a fixed minimum axis is $z\ge2$. Both facet minima are at least four. Thus $z\le7$. Put $t=|E(S)|$ for the projected vertical sites and $R=\partial S$. Then $7z-2t\le24-z$, since the cut is the symmetric difference of both horizontal edit sets and the crossing syndrome. Bipartiteness gives $t\le\lfloor z^2/4\rfloor$. Hence $z\le4$.

## Why four vertical edits cannot occur

At four sites there must be four links, a coordinate square. Equality of the cut size with the sum of the three sizes means all three sets are disjoint subsets of the cut. Hence all 11 horizontal edits are arms leaving the square along the five external axes and the nine crossing defects are the remaining arms. No crossing defect uses either internal axis. A horizontal square through an arm has exactly one other possible arm. On an internal transverse axis the other arm is parallel at an adjacent site. On an external transverse axis it is rooted at the same site. In particular each horizontal cancellation consists of a pair.

For either internal axis, the directional defect count is $11-2f$, with $f$ the number of horizontal cancellations on the axis. Thus $f\le1$. Since each site on each shore has at most two horizontal edits, at most five further cancellations can come from same-site pairs. This gives at most seven cancellations in all, fewer than the required $(6\cdot11-46)/2=10$.

## Two or three vertical edits

Order the horizontal sets $A,B$ by size $n\le m$. Their defect counts add to 46 and both lie from 16 to 30 by the [earlier facet minimum bounds](../../phase81/five/README.md). If $n=4$ the word is itself shortest horizontally and has maximum degree three. The other degree limits are as in the seven-crossing case. The empty result of `upper 6 10` is checked explicitly before skipping the six-edit shore of defect weight 16.

Writing $b=|B\cap R|$ and $L=B\triangle R$, we have
\[
 k=|A\setminus L|=n-3-3z+t+b\le n-4\le2,\qquad |L|=9+n-2k .
\]
The reversed count gives $m+t\ge3+z$. At each site the degree in $B$ is at least $6-n$. A site of degree zero forces $n=6$, $t=z-1$, $b=2(z-1)$, so the other sites all have degree two. The sites then form a connected path or edge. [geo.py](geo.py) includes the zero site separately as a neighbour of a degree-two site. The remaining checks and all deletion roles use the [same complete procedures](../v7/README.md), including the established positive-loss condition.

The 142,298 literal rows reduce to 129,613 terminals covering 128,600 exact square-syndrome orbits. All 12,473,440 roles fail within depth 24, in 48,106,279 nodes. [independent.py](independent.py) checks every literal output against those terminal orbits. It separately regenerates pre-cut placements using radial and tangential choices for **all** cases except $(z,n)=(2,6)$, where it uses up to 16 seeds per weight. Of the 124,088 independently generated candidates, 124,035 match and 53 have explicit cuts. This omits a second full generation in the largest group.

## Verification

Run `python3 -B replay.py` on Linux or WSL with GCC C++20, x86-64 AVX2 and Python 3.10+. It regenerates all seed inputs and checks deterministic counts and hashes. `--summary` checks archived block coverage and tails only. The measured component times total 305.96 CPU seconds, using cached seeds for most groups. A preliminary smaller independent pass took 20.37 CPU seconds. Lean compilation and an extra compilation of the placement worker are separate.

With Arms83 and Core75 available, run `lean -j1 Nine84.lean` under Lean 4.19.0. `Nine84.pack` proves the numerical reduction from slot cardinalities and incidence bounds, `Nine84.classify` verifies all radial square intersections in normalized physical coordinates, and `Nine84.square` checks the cancellation contradiction given its three counts. The bridge from a general graph to this normalization, the enumeration, and the terminal exclusion are outside Lean.
