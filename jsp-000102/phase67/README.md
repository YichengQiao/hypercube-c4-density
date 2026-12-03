# Eleven missing heavy edges in every light-normal facet of profile A

**yicheng qiao · 3 December 2026**

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Main physical Lean theorem](facets/Paper67.lean) · [Clean Lean log and axioms](lean-clean.json) · [Finite replays](public-replay.json)

The finite extremal number is still **682 or 683**. Suppose a square-free 683-edge graph has direction profile A = (88,85,85,85,85,85,85,85). Of the 128 possible edges of its 88-edge direction, 40 are missing. Fix any one of the other seven coordinates and either bit value. Among the 64 heavy edges on that side, **at least 11 and at most 29 are missing**. Both axis choices and the original vertex labels are quantified in Lean. This strengthens the preceding lower bound of five for coordinate half-spaces. It also holds outside all previously enumerated seven-facet families. [Original-edge theorem and trust boundary](facets/Eleven67.lean) · [Previous general character bound](../phase66/README.md)

## Evidence and scope

| Question | Result | What was checked |
|---|---|---|
| All A graphs, every light-normal facet | If \(E\) counts the edges of its two horizontal six-cubes and \(h\) its heavy holes, \(7E\le 13h+1592\). Moreover \(11\le h\le29\). At \(h=11\), the opposite sheets must have 131+132 or 132+132 edges. | Eleven67.profileA and Eleven67.opposite start with actual Q8 edge selections and coordinate-square exclusions. Relabel67 checks all 56 ordered axis choices. Eleven67.SixBounds makes the published 132 edge bound and Zhou's shifted one-shore price 792 explicit. There is no global eight-cube upper-bound premise. [Physical reductions](facets/Address67.lean) · [The Q6 source, Lemma 5.1](https://github.com/zhelizhou/hypercube-c4/blob/47fa353234ddb9adeab83dd91abbae16e649a52b/q8/proof/six-face-bound.md) |
| The eleven-hole boundary | Both opposite-facet possibilities are real in isolation. We exhibit 298- and 299-edge seven-cubes, with 35 joining edges and zero complete squares among 672. | Independent exact matching, equal-size vertex cover and physical edge checks. Sample success counts are 10/192 and 13/192. Joint realization as an eight-cube remains open. [Raw edge tables](eleven-pairs/checked.json) |
| Square-free Q6 with a prescribed full vertex | Exactly 130 edges are possible. An opposite sheet with a full vertex therefore forces \(h\ge12\). | Centered67.construction verifies the 130-edge graph in the kernel. Centered67.upper uses the established maximum 132 and completeness of the high-edge catalogues. Centered67.table scans all 12,236 representatives. [Source, catalogue coverage and clean replay](global/README.md) |
| The 20 specified regular 302-edge facet types | For the one remaining oriented type admitting low-dimensional opposite holes, 142 more orbits are excluded. Of 2,007 exceptional orbits (3,988 labels), **1,865 (3,708 labels) remain**. | 141 signed CNFs have individually C-checked DRAT proofs. Two have actual Lean LRAT receipts. All 141 have an on-demand Lean entry point. Orbit 536452 has a separate exhaustive native propagation proof. Full-span masks at every root and facets outside the list remain open. [Zero-slack proofs](root1/README.md) · [Lean replay by orbit](root1/addon/README.md) · [Slack-four proof](root1/SLACK4.md) |
| Three full vertices on one parity side at distances 4,4,6 | Of the prior 307 signed loss-array orbits, 141 are excluded. The 166 survivors admit 9,372 integral fillings. | The exact integer checks enumerate missing-pair multiplicities and project 34 missing triple stars in 1,624 admissible physical three-faces. All ten previous marginal groups survive. [Certificates and residual](global/README.md) |
| Perturbations of one particular 682-edge seed | Every 683-edge graph must delete an old edge in at least seven different coordinate directions relative to this seed or its isometric image. | Keep67.Q8.atMost682 checks all 28 possible retained direction pairs, with arbitrary additions anywhere, assuming the known Q2–Q6 local maxima. Keep67.Q8.witness checks the seed. [Physical seed and 19,413 weights in Lean](construction/Formal/README.md) |
| Seven-cube layers outside the comparison library | Across 1,648 generated labelled layers and 1,237,278,720 relative placements, at least one certified new layer gave an actual 680-edge graph; two certified new layers gave 678. | Raw physical graphs are square-free on all 1,792 squares. This search concerns the saved pools. Eleven holes removes zero of the separate 3,034 surviving two-period mask orbits. [Construction and controls](construction/README.md) · [Two-period audit](periods/README.md) |

### The key counting argument

Across a chosen facet, \(2h\) of the 128 horizontal vertices lie at missing heavy edges. Their horizontal degrees and the degrees at the other endpoints give 14 integer populations. The six common light directions give 510 edges in the four sheets together. The opposite sheets contain at most 264, so \(E\ge246\). There are 240 three-cubes containing the heavy direction and two of the other six axes. Each can have at most one full three-star centered on either parity side. Together with the four one-shore Q6 prices, this gives a nonnegative residual bounded above by \(312h+38208-168E\). At ten holes, equality forces sixteen horizontal degree-sixes and four degree-fives. Each of the four shores has at most four full vertices; any shore containing four of them permits no degree-five. This excludes ten. The audit checks the physical six-bit geometry and enumerates all 4,096 edge patterns of Q3. [Full proof](paper.pdf) · [Independent physical audit](facets/AUDIT.md)

The first two joint eight-cube trials fixed the actual 298- and 299-edge opposite facets, keeping all 448 edges of the other facet and all 128 joining edge slots free before the direction counts. Both exact models returned UNKNOWN at a requested 40,000 conflicts per board (42,651 and 40,358 actual). The 1.925 CPU-second pilot closed neither board. [Physical models, exact remaining counts and hashes](eleven-pairs/extensions.json)

### The unrestricted model and previous milestone

A four-cycle alternates two different coordinate flips, since each bit must flip an even number of times in four steps and consecutive equal steps repeat a vertex. Deleting edges preserves the square exclusions. If a 683-edge graph has at least 85 in each direction, the eight nonnegative excesses over 85 sum to three. The descending possibilities are A = (88,85,85,85,85,85,85,85), B = (87,86,85,85,85,85,85,85), C = (86,86,86,85,85,85,85,85). This is Q8Directions.counterexample_profile. Sorted66.physicalA checks the symmetry normalization; equal light columns carry no internal ordering. The standalone A instance has 1,024 physical edges, all 1,792 squares, and eight exact column counts, with no restriction on face parity or degree. The same profile is pinned to the phase-43 decision count bits. [Classification](../phase56/formal/DirectionProfile.lean) · [Direction encoding and equivalence](../phase56/decision-a/README.md)

The unrestricted solver returned UNKNOWN after 125,587 conflicts, 1.090 search CPU seconds, and 36,544,512 bytes of resident memory. This run closed zero unrestricted branches. No verified 683 graph has emerged; the other profiles were deferred. The previous separately replayed 682-edge certificate gives the lower bound. This phase again verified 682 distinct unit edges and all 1,792 squares, rejected the witness with (0,8) added (five squares), and rejected a distinct exact-A negative control (940 squares). The phase-53 command reproduced the 3,521 canonical types at D=53, (16,28), minimum defect 9, (l,s)=(9,2) and distance 2. Phase 58 had already excluded them under A by 2,961 parity tests, a complete physical Lean chart, and 559 further checked refutations. [Unrestricted trial](a-probe.json) · [Control and ledger replay](control-clean.json) · [Earlier type coverage](../phase58/README.md)

As of 3 December 2026, the latest reviewed Zhou et al. preprint is v2 of 29 November. It gives the external general upper bound 683. The Q4 price, rational certificate checks and supplementary 27 Q6 proofs have previous local receipts. The global graph-to-upper-bound result is cited; full formalization of that result remains open. [Sources and author-repository heads](sources.json) · [Preprint](https://arxiv.org/abs/2611.27284v2) · [Upper-bound replay boundary](../phase61/upper/prior/README.md)

The frozen clean build compiled 23 modules, including the independent 682 witness and physical profile classification, in **138.422 CPU seconds**. Replaying all eight native jobs against the release tree took **58.254 CPU seconds** and peaked at 271,236 KiB. This included regenerating the physical CNFs for all 141 DRAT proofs and running the full relative-placement census. [Cold module-by-module axiom report](lean-clean.json) · [Per-job timings and output](public-replay.json)

## Clean checkout and costs

Use the public tag, Python 3.11 or later, Linux or WSL, GCC/G++ with C++20, pdfLaTeX, and Lean 4.19.0 at commit 6caaee842e94. The Lean source hashes and dependency order are pinned; the proof uses the bundled standard library. Set LEAN to the absolute path of the installed Lean executable. Theorem 1 is Paper67.facet. Theorem 2 is ExactCenter67.prescribed. Their component statements and individual trust boundaries appear in the table above.

~~~sh
git clone --branch q8-eleven-holes-v1 --depth 1 https://github.com/YichengQiao/hypercube-c4-density.git
cd hypercube-c4-density/jsp-000102/phase67
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
elan toolchain install leanprover/lean4:v4.19.0
export LEAN="$(elan which lean)"
python3 -B clean.py --lean "$LEAN" --receipt /tmp/q8-lean.json
python3 -B checks.py --receipt /tmp/q8-native.json
python3 -B global/prescribed.py --lean "$LEAN"
python3 -B construction/Formal/replay.py --lean "$LEAN"
python3 -B root1/lean.py --lean "$LEAN"
python3 -B root1/addon/verify.py --row 68962 --lean "$LEAN"
python3 -B eleven-pairs/extensions.py
python3 -B ../phase66/native.py --receipt /tmp/q8-controls.json
python3 -B build_paper.py --output /tmp/q8-paper.pdf
~~~

The Lean main theorem prints `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`. Native reflection appears in the finite address and cube-geometry tables. The two Q6 inputs occur in the theorem type rather than in this axiom list. Independent standard-library geometry checks take about 0.016 CPU seconds. The 141 zero-slack proofs used 83.124 CPU seconds for discovery and checking and 8,194,613 compressed proof bytes. The additional slack-four tranche used 27.81 CPU seconds. Two distinct LRAT rows used 3.687 and 3.072 CPU seconds, with peaks 625,604 and 599,168 KiB respectively. The general seed-price proof and the concrete 28 boards took 16.875 Lean CPU seconds. The timings describe separate tasks; neither full-A runtime nor proof size can be extrapolated from them. The next bounded decision is to couple the two actual facets at the eleven-hole boundary, including their eight direction counts and join matching. A high-edge opposite facet alone passes the physical controls. [Proof costs](root1/README.md) · [Rooted-six and integer replay](global/README.md) · [All checksums](release-files.json)
