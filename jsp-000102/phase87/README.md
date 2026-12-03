# Two excluded facets of profile A in the eight-cube

**yicheng qiao · 4 December 2026** · [Research note](paper.pdf) · [TeX](paper.tex) · [Lean 4 core](Standalone.lean)

In a four-cycle-free graph with counts $(88,85^7)$, cut along any axis of size 85. Neither facet can have the following direction counts, in any order of the six ordinary axes. The last entry belongs to the axis of size 88.

| Counts | Opposite types | Group and quota combinations tested | Evidence |
|---|---:|---:|---|
| $(38,40,40,41,43,44,51)$ | 128 | 159,918 | [First distribution](q1/) |
| $(38,40,40,42,43,43,51)$ | 99 | 257,754 | [Second distribution](q3/) |

For any two free seven-cubes of the indicated aligned complementary counts, their intersection has matching number at least 44. Thus at most 84 of the 128 sites can be joined. [Explicit pairs](positive/) support 77 and 76 joins respectively. If a 297-edge facet has 51 distinguished edges and ordinary counts including 38,40,40, the remaining three must be 42,42,44. In the wider [38-edge setting](../phase84/spectrum/REVERSE.md) indices 2,4,6,7,8,9 remain open.

**Independent of profile**, if a free 683-edge graph has exactly 57 even-occupancy squares, its distance from the fully odd labellings must be 15 and every axis must occur in at least seven even squares. The minimum is 7,9,11 or 13. The [previous floor](../phase84/) of 57 has not increased. The [historical 3,521-type ledger](../phase66/native-sources.json) was rerun through phase 66 in the controls. The native exclusion of $D=53$ comes from [phase 81](../phase81/). The ledger alone is insufficient to infer it.

**Still unresolved.** No hypothesis forces one of these facets. The general direction bound of 84, all three whole profiles A, B, C and the 683-edge decision remain open. The [published bound of 683](https://arxiv.org/abs/2611.27284v2) remains external to Lean. The [source log](sources.json) pins four author repositories. The [682-edge certificate](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json) is prior work. Both physical checks found zero four-cycles. Adding the edge $(0,8)$ creates five.

## Formal boundary

[Lean module log](lean-all.json) · [Isolated build and printed axioms](lean-main.json) · [Inputs and file hashes](release-files.json) · [Development checks](checks.json) · [Checks on the public copy](cold.json)

* Theorem 1 is Atlas87.forbidden. The Lean proof needs a covering input in the physical frame and the grouped search decisions. Swap87 verifies the isometry used for the two readings. Roots87 and Atlas87 certify the group membership, coverage of all stored IDs and subgraph inclusions. Groups are formed before swapping. A join budget covers the same sites in either reading. Price87.four and Price87.twoViews take actual matchings and valid prices as inputs.
* Theorem 2 is Pair87.survivor, given the preceding inputs, the earlier column bounds and exclusion of the three-40 case.
* Theorem 3 is Five87.seven, with the preceding distance inputs and the four tests in Five87.Finite. Five87.cover proves that no split is missing. Parity81.physical supplies oddness of the minimum. Even87.trim bounds the distance of a facet when the full distance is 15.

Neither a receipt nor its hash proves a finite rejection inside Lean. The major native runs were performed once. Independent programs checked the projections, placements or physical obstructions as specified for each component. Some controls share the original banks. The standalone proof uses only the standard axioms propext, Classical.choice and Quot.sound. Earlier modules using native evaluation are identifiable in the full build log. The full build started without prior .olean files.

## Reproduction

Use the q8-two-facets-v1 tag, Lean 4.19.0 commit 6caaee842e94 (standard library only), Python 3.11+, Linux or WSL and GCC C++20 with AVX2, POPCNT and BMI2. For the whole model and combined checks install the pinned [phase 80 SAT dependencies](../phase80/README.md). Use no Python optimization flags. Run these commands here. The modular build path must initially be absent.

~~~sh
python3 -B verify87.py
python3 -B main87.py --lean lean --receipt /tmp/one87.json
python3 -B ../phase76/build76.py /tmp/full87 --lean lean --receipt /tmp/build87.json
for n in 76 77 78 79 80 81 82 83 84 85 86 87
do
    python3 -B ../phase$n/last$n.py /tmp/full87 --lean lean --receipt /tmp/build87.json || exit 1
done
python3 -B cold.py /tmp/controls87.json
python3 -B build_paper.py --output /tmp/note87.pdf
~~~

Alternatively copy Standalone.lean alone into an empty directory and run `lean -j1 -DwarningAsError=true Standalone.lean`. Rebuild the paper with pdfLaTeX. The short checks use an empty temporary directory for the all-even census. For the full facet exclusions follow [q1](q1/README.md) and [q3](q3/README.md). For the full distance exclusion use fresh working directories and run the following.

~~~sh
python3 -B filters/replay.py
python3 -B prior/replay.py
python3 -B arms/geo.py /tmp/arms87
python3 -B arms/solve.py /tmp/arms87
python3 -B arms/audit.py /tmp/arms87
python3 -B six/geo.py /tmp/six87
python3 -B six/solve.py /tmp/six87 --two
python3 -B six/physical.py /tmp/six87
python3 -B retries.py /tmp/arms87 /tmp/six87
~~~

The flat branches use the [role inequalities](filters/) and [split transfers](prior/). For the 6+9 split, a shorter repair on the six-edit side would imply the excluded 5+10 split by copying. This gives the degree cap of three. We try the defect count on the six-edit shore from 18 to 34 in steps of two and keep a cut minimizing it among flat 6+9 representations. The positive branch uses [Arms83.pack and the reversed placement algorithm](../phase83/arms/) with 52 horizontal even squares. Only full transformed square lists are merged. The independent reverse run shares the seed generation. For the deepest 120 roles, the optimized and earlier implementations both reject, visiting 221,742 and 221,900 nodes respectively.

## New opposite-facet census

[Counts](even/far.json) · [Independent check](even/audit.json) · [Distances](even/radius.json)

Run `python3 -B even/replay.py` to regenerate the two all-even rows. To retain the lists, run `even/opp87.py`, then `even/far.py`, `even/check.py` and `even/radius.py` with the same scratch directory argument and an additional 20 for the last command. Each line of e2 and e7 contains arm ID, independent-set capacity, two stabilizer orders, twelve sheet-column masks and the nonempty list of 37-site masks. The distance code 21 denotes strictly greater than 20. At distance 15 with cut incidence at most nine, only 4,406 and 3,880 of these facets respectively pass the distance test. None is asserted to be extendible. The normal of this facet need not have small incidence.

## Costs and next decision

The first spectrum used about 1,212 CPU seconds including preparation. The second used 1,172 seconds for sweeps and pricing plus 71 for a second worker on selected rows. Peak worker RSS was 1,865,232 and 1,805,232 KiB. The four repair branches used about 2,587 CPU seconds with the listed geometry and physical checks. The clean 343-module build took 1,281.32 CPU seconds, the isolated 29-name build 199.63 seconds. These are separate recorded costs, excluding exploratory runs and repeated checks. No paid compute was used.

[Whole A](whole.json) tests the entire remaining profile under the exclusions, the $D=57$ slice and $D\ge59$. Each returned UNKNOWN after 100,000 conflicts. The DIMACS streams are about 10.6 MB each. No UNSAT proof was produced and its eventual size is unknown. The direction permutation and translation test uses a prefix of the edge order. A lexicographic maximum under the full profile-preserving group passes every prefix comparison. All bans are applied to both sides of every ordinary axis and all orders of the ordinary counts. The analogous three-dimensional model was compared to all 4,096 edge masks, including exact direction and even-square counts.

Next consider indices 4 and 6 using their 184 and 281 opposite facets. For minimum seven at $D=57$, a radius-four facet on that minimizing axis forces a flat preferred word by Even87.extremal. Neither route assumes that the unresolved profile must realize a narrow facet restriction.
