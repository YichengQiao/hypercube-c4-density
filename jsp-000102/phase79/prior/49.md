# All 5,618 minimum-eleven patterns at 53 even squares and repair distance 15 are excluded at 683 edges

No square-free 683-edge subgraph of Q₈ has precisely 53 squares of even occupancy, nearest all-odd repair distance 15, and minimum directional crossing count 11. The earlier complete geometric catalogue has 5,618 square-parity isometry classes. Stage 48 eliminated 3,408 by degree pricing. This stage excludes the remaining 2,210, with two executable proofs of those exclusions. [Earlier coverage and density proof](../../phase48/mineleven/README.md) · [Frozen residual IDs](../../phase48/mineleven/survivors.json.gz) · [Combined counts and empty residual list](final.json)

The numerical proof is for exactly 683 edges. The global existence question reduces to this cardinality by edge deletion. Cardinality reduction can change the square-parity profile of an individual larger graph. The result here applies to this specific directional crossing count and repair distance.

## Common mathematics

Let G be a hypothetical target and T one of the 15-edge representative words. T gives a fully odd source H by flipping its edges in G. A distance-15 word exists for every class under the stated hypotheses, by the earlier census. Conversely every graph of the represented syndrome differs from the fixed reference graph toggled on T by a vertex cut. Indeed a cochain with zero parity around all coordinate squares integrates to a vertex function by commuting adjacent coordinate steps and cancelling repeat steps. This recovers every physical labelling after transporting the syndrome to its representative. Let M=H∖G, A=G∖H, r=|M|, and U=H∪G. The mask bits for M are in the order of the 15 integers on the input row, each encoded as eight times the lower endpoint plus the axis.

The target has at least nine empty squares and they cannot all be met using four cube edges. Every empty target square meets M, so r≥5. Since |H|=668+2r and the fully odd class has maximum 682 in dimension eight, r≤7. Each of the marked 15-switch charts therefore has exactly 14,443 deletion masks to examine, before using any geometric restrictions. [Nine-empty-square theorem](../../phase37/eight-terminal/README.md) · [Four-edge transversal exclusion](../../phase38/four-audit/README.md) · [Scope of the all-odd upper bound](../../phase48/roles/README.md)

Write q(d)=(d−5)(d−6)/2. For any graph on Q₈, count empty squares Z, squares containing two opposite selected edges O, full squares F, and total degree charge Q=Σ q(d). Counting the selected wedges on each square gives Z−O+F−Q=3|E|−2048. In particular Z_G−O_G−Q_G=1. The source has only odd squares, hence Q_H=44−6r. Its vertex charges on the two parity shores are equal: each three-edge square contributes one selected wedge to each shore, each one-edge square contributes zero, and the degree sums on the shores coincide. Thus each shore has budget 22−3r. The union has 683+r edges and every square contains a source edge. It follows that F_U=1+3r+Q_U+O_U.

A union-full square must include a deletion to avoid a target four-cycle, and it contains an odd number of additions by source parity. Denote the set of all squares obeying these two necessary conditions by B. The set P of possibly empty target squares consists of squares avoiding all additions and containing an odd number of deletions. Thus |B|≥1+3r and |P|≥9. All possibilities are among the at most 105 squares meeting the switches. In fact |B|≤26: each candidate uses at least two switches, and the sum over squares of the integer part of half the switch count is (7·15−53)/2=26.

If four edges hit P, they hit all the target empties, impossible. If any a∈A and at most r−1 arbitrary physical edges meet every square of B avoiding a, then remove a and these cover edges in U (discarding cover edges outside U). Pad the deleted set to exactly r edges in U. Every union-full square has been hit, and the resulting square-free graph still has 683 edges. Its distance from H is at most 15−2=13, which contradicts the established all-target lower distance. The argument allows the cover to use any of the 1,024 physical edges. In particular it includes the old balanced rollback test, since the original deletions still unreturned together with the withdrawn additions hit the union-full squares in any successful rollback. [Distance separation](../../phase39/MANUSCRIPT.md) · [General all-edge repair argument](../../phase46/cover_audit/README.md)

## Independent physical proof from all deletion masks

The self-contained route uses new C++ for the cover calculation and for the physical terminal. It reads the frozen 2,210 IDs and word list, and checks all 15 switches, the 53 defective square positions and the minimum of the eight direction counts on every input word. Its initial counts are

| Condition | Remaining masks |
|---|---:|
| r=5,6,7 on every input chart | 31,919,030 |
| Full/empty candidate counts | 329,359 |
| Four-edge empty cover and arbitrary-edge undo tests | 268,038 |
| Physical propagation, with no extra edge decisions | 408 |
| Physical propagation, up to ten extra edge decisions | 26 |
| Physical propagation, up to twenty extra edge decisions | 0 |

At the cover stage, branch on all four edges of an uncovered square. Greedily finding more pairwise edge-disjoint squares than the current budget rules out a cover. The independent code constructs square incidence in reverse coordinate order. The complete role list agrees mask for mask with the inherited program at this checkpoint. [Cover code](altmarks.cpp) · [Exact incidence counts and mask digest](coarse-count.json) · [All 268,038 surviving role assignments](coarse.json.gz)

The physical terminal starts from the all-odd reference edge value given by the parity of coordinates above the edge direction. One vertex spin per point represents all fully odd graphs. A parity disjoint-set structure implements the equalities imposed by each fixed source edge. Fix the fifteen source edge values according to the deletion mask. For each candidate square in B with two switches, one of them is a deletion and the other an addition. The remaining two source edges agree by odd parity. Assign both to 1 for a full union square, or both to 0 for a nonfull one. A three-switch candidate has one addition and two deletions, forcing its fourth source edge to be present. A four-switch candidate has no free edge. These last two kinds are necessarily full. Enumerate all these choices consistently, permitting at most |B|−1−3r nonfull candidates. If exactly f remain full, the available union charge is f−1−3r.

For each touched square enumerate the eight odd source patterns. Retain only patterns consistent with the fixed physical bits, the prescribed union-full status, target square-freeness and the available union charge. Pin source values forced by all its remaining patterns. Sum minimum union opposite-pair costs, maximum contributions to Z_G−O_G and maximum numbers of empty squares independently across touched squares. Squares outside the switch support have odd occupancy in all three graphs and contribute zero to these square counts.

At each of all 256 vertices, let p,m be its incident addition and deletion counts. The feasible source degrees d lie between the number of pinned source ones and eight minus the number of pinned zeroes. Use q(d), q(d+p) and q(d+p−m) on that same interval for H,U,G. Independent minima over vertices give lower bounds on the true charges. Reject if the union exceeds f−1−3r after paying minimal opposite squares, either source shore exceeds 22−3r, fewer than nine target empties are possible, or the maximum of Z_G−O_G minus the lower bound on Q_G is below one. Recompute allowed individual degrees with the other vertices kept at their minima, and pin the remaining arms where an endpoint of the degree interval forces all of them. At a fixed point, branch on one still-free touched edge when the allowed depth permits; both source values are included. When the depth limit is reached, retain the state. This proof does not use the old endpoint-component filters, the one-shore savings test, a coupled two-shore knapsack, or a SAT solver. Its two substantive earlier structural inputs are the empty-square restrictions and the distance separation used by the cover tests, alongside the fully odd upper bound and the complete frozen class list. [Physical terminal](local.cpp) · [Driver](independent.py) · [Final depth-20 receipt](independent-coarse20.json.gz)

## Original endpoint route

The first implementation reuses the previously checked fifteen-switch D=53 kernels unchanged. No assumption on the minimizing direction enters their role arguments. Its uniform 32-class pilot and the disjoint other 2,178 classes give the following combined results.

| Stage | Surviving classes | Surviving roles | Distribution of roles by r=5,6,7 |
|---|---:|---:|---|
| Empty cover and balanced undo | 2,203 | 274,342 | 260,088 / 14,253 / 1 |
| Arbitrary physical-edge undo | 2,203 | 268,038 | 254,302 / 13,735 / 1 |
| Joint endpoint spin fields | 2,070 | 96,864 | 92,409 / 4,454 / 1 |
| Exact union-full enumeration and propagation | 0 | 0 | 0 / 0 / 0 |

This terminal examined 500,596 candidate configurations and 441,594 propagation nodes. Its zero additional *edge* decision depth retains any unresolved case. It can branch on marked-square empty/nonempty states. The allowance (7·15−53)/2−1−3r=25−3r enters the endpoint bound. If a switch root has four incident toggles, flipping its star gives another 15-edge correction and changes the deletion count to r+4−d_H, still between five and seven. More generally, flipping vertex stars independently on either shore shows that Σ max(0,d_H+d_T−8) on that shore is at most r−5. These are extra checks in the original route. The independent physical proof works without both strengthenings. [Primary implementation](sweep.py) · [Pilot receipt](pilot.json.gz) · [Remaining 2,178](rest.json.gz) · [Inherited local proof](../../phase48/roles/README.md)

## Replay and limits

From the project directory containing phase49, run in Linux or WSL with Python 3.10+ and a C++20 compiler supporting POPCNT:

~~~sh
python3 -B phase49/roles/replay.py
python3 -B phase49/roles/replay.py --both
~~~

The default rebuilds both new C++ programs, checks all cover roles and all three physical depth passes, checks their exact ID joins and cross-checks the primary checkpoint digests. The independent proof runtime was 6.090 CPU seconds, 10.498 elapsed seconds and 124,704 KiB peak resident memory. The optional second command additionally repeats both primary batches. The two primary recording runs together took 17.917 CPU seconds, with an individual peak of 158,536 KiB including compilation. The masks and words are local data only. The preceding seven-dimensional/external claims used by earlier stages, the completeness of the 5,618-class catalogue and its earlier 3,408 exclusions remain inherited evidence. [Final ledger and default measured run](final.json)

