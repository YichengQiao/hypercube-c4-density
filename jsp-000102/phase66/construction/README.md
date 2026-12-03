# Unrestricted horizontal slot changes around two actual Q7 pairs

We cut along coordinate 7 and require 85 vertical edges. The remaining
seven directional totals must sum to 598, with six counts of 85 and one
of 88. The heavy horizontal axis may move. For the 448 physical Q7
slots let r be the old multiplicity across both shores and m the new one.
Write k = Σ(m−r)₊ = Σ(r−m)₊. Each multiplicity belongs to {0,1,2}.
A jump by two contributes twice. Reassigning a single to the other shore
costs zero. Individual shore sizes, coloring, and cross sites are free.

* **Around the 299+299 pair**, a square-free A construction requires
  **k ≥ 6**. Even without a prescribed cross set or required number of
  cross edges, the only square-free pair with k ≤ 4 and the prescribed
  seven-axis totals is the original pair up to a shore exchange.
  Relative to the 682-edge labelled source, the horizontal edge-list
  symmetric difference is at least 12 and the full Q8 edge-list symmetric
  difference is at least 13.
* Define the previous window by permitting multiplicities {0,1}, {1},
  {1,2} at old empty, single, double slots respectively. The previous
  rigidity result rules out zero violations. In the case of one violating
  slot and **arbitrary k**, 4,512 of 4,634 signed physically located
  heavy-axis choices are excluded. The other 122 must be a newly doubled
  slot. Their horizontal heavy axis is 1 in 93 cases and 4 in 29.
  `replay.json` lists the actual pairs (heavy axis, physical slot).
  These surviving records are necessary cases.
* **Around a different 298+300 pair**, every choice of exactly 85 crossing
  vertices leaves at least **11 original common edges** with both ends
  chosen. This minimum is attained. Arbitrary horizontal changes in both
  layers capable of producing a square-free 683-edge A graph must have
  k ≥ 11. There is a 679-edge zero-square source with 81 cross sites, so
  relative to that labelled graph the horizontal difference is at least
  22 and the total physical edge difference at least 26. In the distinct
  problem of only deleting horizontal edges and freely choosing 85 cross
  sites, the exact largest square-free total is 672.

All these statements concern specified labelled pairs and their simultaneous
isometries. The A restriction fixes the direction of the cut to a light axis.
No unrestricted 683-edge witness was found.

## Complete unrestricted transport shells

For the 299+299 source the common graph has matching number 44. At each
stage choose a matching of size at least 44 in the surviving old common
slots. To use 85 cross sites, every remaining common edge must meet the
other 43 sites, so another old double of this matching must be reduced.
Branch on its first reduced edge in the fixed ordering of that matching,
forbidding earlier alternatives down that branch. If the matching number
drops below 44, fill the remaining decreases in increasing slot order,
allowing a second unit on an old double. This partitions every feasible
decrease multiset. Promotions can only enlarge the common graph. Its final
matching is tested after promotion.

Every horizontal square has aggregate multiplicity at most 6 because
each shore contributes at most 3. Initially 459 squares attain six,
and every one of the 256 promotable slots occurs in at least one. Assign
one such tight square to each slot. Every promoted slot must have a
decrease on its anchor square. The program enumerates those slots and
allows every promotion consistent with the directional quotas and current
square capacities. At the last decrease a slot with two still-tight
incident squares cannot become promotable. Two different coordinate
squares through the same edge share only that edge, and a slot cannot
simultaneously be a decrease and an increase. Thus, when currently open
slots cannot supply k units, the final decrease must lie on the unique
remaining tight square of some slot. The enumerator also handles slots
with no original tight square for the independent second source.

The default threshold of 44 is applied to k=0,...,5 in `census5.txt`.
For k=5, the search branched at 1,803,183 matching nodes and inspected
49,922,857 decrease multisets after the above last-decrease pruning.
No promotion assignment met the direction and face tests after the old
matching dropped below 44. Through k=4, `all4.txt` reruns the search
with matching threshold 65, which a seven-cube cannot attain. Thus no
graph is discarded by matching. At k=0,...,4 respectively there are
1, 5, 21, 86 and 415 occupancy maps. A full-support square must see
both colors among its singletons. Two singletons in such a square impose
opposite colors. Contract these forced parity relations, reject any odd
cycle, then enumerate all component orientations up to the global shore
exchange and check all remaining squares. `color.py` finds just the
original pair. The source already has a square-free 682-edge gluing.
The inherited one-square 683-edge control remains the closest physical
example reported relative to this source.

## One violation at any transport distance

For an old zero slot z let p_z indicate promotion to at least one, and
for an old double t let d_t indicate demotion to at most one. Old singles
have baseline occupancy one. An exceptional unit has sign σ and axis j.
The positive case doubles an old empty or single, while the negative case
empties an old double or single. Physical direction i satisfies

    Σ d_t − Σ p_z = old_i − target_i + σ · [i=j].

An old square with occupancies (0,2,2,2) always imposes
p_z ≤ d_a+d_b+d_c, even with the exceptional unit. If no double is
demoted and the zero slot is promoted, one shore is full. There are
109 such physical rows. The seven direction equalities and the 0/1 boxes
suffice for 85 of the 98 signed-axis types using 293 exact Farkas leaves.
All 49 negative types are excluded.

For each remaining positive exceptional site e add the physical
square-sum rows through e, with an extra +1 at that slot. If e is an
old empty slot also fix p_e=1. An 85-site crossing set gives a cover
of size 43. Any physical matching of 44 in (original common slots)∪{e}
must lose a member other than e, since e is forced double. Specified
matchings are checked edge by edge for this purpose. An additional
839 Farkas leaves with these rows exclude 353 of 476 sites.
For a positive exception k=1+Σp_z. The unrestricted k≤5 proof gives
Σp_z≥5. Combined with one more integer certificate and its actual
matchings, this excludes another site. The remaining 122 are all listed
with no cutoff interpreted as a negative result.

The arithmetic verifier rebuilds every row in physical coordinates. For
rows A x≤b, E x=c, and any nonnegative λ and signed μ, feasibility in
[0,1] requires 0≤ λ·b+μ·c+Σ max(0,−(λA+μE)_i). At a coordinate pinned
to v, the corresponding summand is v times its signed coefficient. A
binary split covers both values. Each declared leaf gives a strictly
negative integer upper bound. The optimizer is used only to discover
certificates. `pilot.json` records the preliminary floating-point
HiGHS experiment and is not part of the proof.

## Independent 298+300 pair and the exact crossing loss

The raw facets of `alternate.edges` are the two from the stage-64
`layers/control-7-298-2.edges` physical construction. Stage 64 independently
compared their signatures to the 11,244-type preexisting library; both
were absent. The present stage inherits this historical library comparison.
Here both facets, their horizontal totals, and all 1,792 Q8 squares of
each displayed graph are directly checked.

In their 197-edge physical intersection, `matching-capacity.json`
exhibits 140 distinct edges of maximum degree 3. Any set of 43 vertices
can meet at most 129 of these edges. An explicit 43-vertex set in the same
file leaves exactly 11 of *all* 197 edges uncovered. Its complement gives
85 cross sites. Every uncovered common horizontal edge makes one vertical
square, and the two old shores have no horizontal four-cycle. Thus
`alternate-683.edges` is an A-profile 683-edge graph with exactly
11 full squares. Delete one horizontal copy of each uncovered edge to
obtain `alternate-672.edges`, with square histogram (1,294,81,1416,0).
This deletion optimum and the 11-unit lower bound follow from the physical
140-edge certificate and the 43 vertices, independently of numerical
optimization.

## Replay and cost

From this directory, with Python 3.10+ on Linux/WSL and a C++20 compiler:

~~~sh
python3 -B replay.py
python3 -B replay.py --full
~~~

The first command checks the complete 98-type accounting, every exact
certificate, the physical matching and 43-cover witnesses, both Q8 edge
lists and the coloring of every stored occupancy map. It also regenerates
the native enumeration through k=3. The second regenerates the full
physical enumerations through k=5, k=4 with all matchings admitted, and
k=6 for the alternate pair. `replay.json` records the default run at
2.787 CPU seconds, 8.930 wall seconds, and 110,392 KiB peak, including
compilation. Outside this directory replay uses only
`../../phase65/construction/{source.edges,board.py,prices.py}` and
`../../phase64/layers/{physical.py,matching.hpp}`.
The bundled `alternate.edges` is the labelled stage-64 control above.

The two main 299+299 native scans took 8.24 and 8.79 CPU seconds. The
independent 298+300 shell through k=6 took 0.60 CPU seconds. The
signed-type Farkas scan took 5.51 CPU seconds, the two location-specific
passes 14.04 and 13.30 CPU seconds, and the preliminary 98 integer
programs 3.99 CPU seconds. These times refer to the recorded computational
passes; compilation, exploratory controls, and ordinary replay are separate.
The signed proof uses only staged local inputs. No external upper bound
on the hypercube extremal function enters these results.

`Capacity66.lean` reads the two embedded physical Q7 edge masks in the
sparse numbering 7x+d and computes their actual 197-edge intersection.
`Capacity66.uncovered_eleven` proves for **every** Boolean predicate on
128 vertices of size at most 43 that at least eleven common edges miss
it. The kernel verifies three physical matchings of total size 140.
`Capacity66.attained` checks a particular predicate of size 43 missing
eleven. Run `python -B capacity_lean.py` to check that the physical inputs
regenerate the embedded data, followed by `lean Capacity66.lean` with
Lean 4.19.0. The former theorem uses propext, Classical.choice and
Quot.sound, and the latter uses propext only. The receipt for the standalone
clean compilation is `lean.json`. The unrestricted transport shells and
4,634-site classification remain native checks.
