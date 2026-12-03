# Aperiodicity at a 302-edge facet of the eight-cube

**yicheng qiao · 3 December 2026**  
[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Literature and author snapshots](sources.json) · [Clean native log](native-core.json) · [Lean core log and axioms](lean-core.json)

The finite interval remains **682 ≤ ex(Q8,C4) ≤ 683**. No 683-edge square-free graph has been found. This release proves two restrictions on potential witnesses.

* In profile **A = (88,85,85,85,85,85,85,85)**, suppose the dense quadrants form a regular tournament and a light-normal facet has **302 edges**. The set of 40 absent heavy-edge positions in the entire graph has **trivial translation stabilizer**. The argument tries every eligible 302-edge facet, allows every compatible opposite seven-cube, and assumes a period only of the heavy mask. The 39 terminal CNFs have individual C and Lean refutations. [Geometric census](censuscheck/FACET302.md) · [39 Lean receipts and formula hashes](censuscheck/terminal_lean.json)
* In **any** square-free 683-edge graph, if one parity side contains three degree-eight vertices and a degree-four vertex, the two coordinates constant on all three full vertices together contain **at most 169 edges**. Thus one actually contains at most 84. The bound applies to every distribution of directions in that degree branch. The underlying local signed six-face inequality is an upstream result. [Integer certificate](global/common-certificate.json) · [Independent check](global/common-checked.json) · [Normalized physical Lean theorem](global/FacePrice64.lean)

## What the counts mean

| Quantity | Scope | Result |
|---|---|---:|
| Six-cube ambient isometry classes | All square-free physical graphs with 131 / 132 edges | 12,114 / 122 |
| Six-cube labelled graphs | Same two sizes with labelled coordinates and vertices | 543,928,320 / 3,375,360 |
| Seven-cube facet classes | 302 edges with five 132-edge and nine 128-edge faces in the regular A incidence pattern | 20 |
| Seven-cube labelled facets | Same pattern with 38-edge axis fixed | 430,080 |
| A with exactly two heavy-mask periods in the sense of two independent generators | Previously open orbits, all of profile A, regular or otherwise | 3,258 → **3,043** |
| Labelled heavy masks on that frontier | Heavy axis fixed, remaining axes labelled | 476,403,200 → **447,413,120** |
| Seven-cube layer gluing | Two distinct 682-edge sources, independent bounded edits, all relative placements | 682 / 680 |
| Gluing 302-edge facets to new 296-edge partners | 13,033,543,680 counted directional deletions and placements from 316 specified parent layers | 677 |

The two-period ledger removes 28 orbits by scalar sums, 179 further orbits by exact integer duals and eight further orbits by fixed physical tables. Every intersection is calculated with the archived identifiers. Its subtraction and the regular-facet theorem have different universes. For the 215-row reduction see the [combined ledger](census/coverage.json), [remaining masks](census/remaining.json.gz) and [eight explicit refutations](fixed/README.md).

## From a graph to 39 terminal formulas

The 40 missing heavy edges have addresses M in the seven light coordinates. A period is a vector t in that seven-dimensional binary address space with M XOR-translated by t equal to M. The regular alternative assumes that every geometric heavy edge, selected or absent, lies in at most six dense six-faces fixing two light coordinates. The earlier physical dichotomy then gives a regular tournament, with exactly one quadrant of at least 129 edges for each light pair. On the chosen 302-edge seven-facet exactly five six-faces attain 132 and the other nine have 128. The two sides normal to the heavy direction have 132 edges each. The remaining three dense faces each restrict both 132-edge layers to a pair of actual five-cubes. [Physical dichotomy and normalization](../phase59/global/README.md)

The census fixes one of the two 132-edge layers up to cube isometry and labels the other freely. Of 18,887,424 boards at the required direction sums, exactly 70 pass all three dense-face lookups. Completing the crossing set on the eight vertices that these three half-faces miss gives 56 anchored answers. Quotienting by physical signed permutations gives 20 classes. A second program enumerates the same 56 physical graphs and checks each one's 672 squares and 14 facet sizes. No catalogue of sampled seven-cubes occurs in the completeness argument. [Q6 atlas](census/atlas132.json.gz) · [Second enumeration and stability checks](censuscheck/README.md)

The heavy mask has halves of sizes 38 and 50, so no period swaps them. Six possible known halves have no nontrivial translation. In the other fourteen roles the only possible period exchanges pairs by XOR 56. The unknown half has fourteen holes, hence exactly 3,365,856 seven-pair choices before screening. After the common opposite-half screen there are 49,536 choices to try against each of the 14 roles. The conditional four-cube capacities leave 8,154 role/mask pairs, all with a saturated partition. Exact sums leave 4,608. Agreement on overlapping physical slots leaves 363. Physical squares and direction sums leave 324. The stabilizer of each fixed seven-cube partitions these boards into 39 orbits. Each has an unsatisfiable physical decision formula. The coverage uses free upper and crossing edges on both heavy slices with their labelled directional counts. [Full independent propagation](censuscheck/propagate302.json) · [Stabilizer ledger](censuscheck/stabilize302.json) · [Terminal formulas and traces](census/terminal)

The local optimizer accounts for both selecting a crossing vertex and deleting a conflicting horizontal edge. Its 942 saturated tables contain 304,989 physical assignments. A second implementation works with two three-cubes and all 256 crossing subsets, recovering those tables and all 21,248 conditional capacities. [Reconstruction](censuscheck/conditional.py) · [Checked tables](censuscheck/conditional.json) · [Coordinate mapping audit](censuscheck/layout302.json)

For each of the 20 facets there is a real 296-edge opposite layer with the correct direction counts and an **aperiodic** far-side heavy mask that passes every one of the twenty scalar conditional inequalities. Subgraph matching in the published finite construction pools and existence of a suitable unrestricted opposite layer are separate questions. [Construction and true matching sizes](extend302/README.md) · [Aperiodic projection controls](unrestricted302/README.md)

## Reproduction and formal boundary

Use a checkout containing the earlier releases. The pinned Lean toolchain is **4.19.0** with Std, plus its shipped LRAT checker. The native core uses Python 3.12.3 and GCC 13.3.0 on Linux/WSL; the code requires C++20. For SAT replay the pinned packages are python-sat 1.9.dev25 and six 1.17.0. The DRAT verifier is the tracked C source in proof/q6_recheck. The sparse dual discovery script optionally uses SciPy 1.18.1 and NumPy 2.5.4. Checking archived dual certificates uses only integers and the Python standard library. The core driver copies only the hashed files to an empty directory and rebuilds the native tools or Lean modules.

~~~sh
cd jsp-000102/phase64
python3 -B replay_core.py --native --receipt /tmp/q8-native.json
python3 -B replay_core.py --lean /absolute/path/to/lean --receipt /tmp/q8-lean.json
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r ../phase63/nextfaces/fullpilot/requirements.txt
python3 -B ../phase59/controls.py
python3 -B ../phase59/upstream/replay.py --core
python3 -B censuscheck/conditional.py
python3 -B censuscheck/period_front.py
python3 -B censuscheck/layout302.py
python3 -B censuscheck/propagate302.py
python3 -B censuscheck/stabilize302.py
python3 -B censuscheck/terminal_lean.py --lean /absolute/path/to/lean
python3 -B censuscheck/umbrella.py --lean /absolute/path/to/lean
python3 -B fixed/portable.py --public ../.. --rev 54f53471b1b952c8817ef4636cdaee5a34d1b391 --lean /absolute/path/to/lean
python3 -B global/common.py
python3 -B global/kernel.py --lean /absolute/path/to/lean
python3 -B global/price_kernel.py --lean /absolute/path/to/lean
python3 -B layers/replay.py
python3 -B layers/portable.py --public-root ../.. --full
python3 -B extend302/closure.py --full
python3 -B build_paper.py --output /tmp/q8-302.pdf
~~~

[Input lock](core-lock.json) · [Physical direction classification](../phase56/formal/DirectionProfile.lean) · [Full A encoding and symmetry coverage](../phase56/decision-a/README.md) · [Original 3,521-type ledger and scope](../phase59/upstream/README.md) · [Previous A closure of those 3,521](../phase59/README.md) · [Literature/upper-bound scope](../phase57/sources.json)

The 39 declarations `Facet302_64.Case00.full_unsat` through `Facet302_64.Case38.full_unsat` prove full encoded-formula unsatisfiability. The terminal checks use `Lean.ofReduceBool`. The complete graph-to-frontier enumeration and its alternative native reconstruction are supplied separately. `Dense64.physical20` checks each explicit seven-cube, `Dense64.survivingTranslations` checks its within-facet heavy translations, and `Dense64.noSwappedPeriod` rules out a translation that swaps unequal halves. `FacePrice64.rare169` is stated on a physical graph with the normalized root and degree data and the upstream signed six-face bound. `Q8Directions.counterexample_profile` classifies all possible counterexample profiles. The public upper bound of 683 is cited from Zhou et al. v2. Its full proof is external to the Lean build. The Minamoto witness, tested on all 1,792 squares, supplies the lower bound. [Upper-bound paper](https://arxiv.org/abs/2611.27284v2) · [Versioned author archive](https://github.com/lisresearchgroup/math-rsi/tree/v6/plugins/hypercube-extremal/archive/q8-683)

## Budgets and remaining decision

The combined Lean declaration is `Facet302_64.aperiodic_of_coverage`. Its inputs include the heavy total of 88 and two native coverage results. The oriented near half matches a member of the 20-row table. If both halves had translation 56, one of the 39 actual terminal formulas would have a model. With these premises it proves that a translation preserving the combined mask fixes both halves and has zero displacement. A fresh 41-module build took 69.51 CPU seconds, peaked at 688,116 KiB, and reported `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. The normalized direction theorem `FacePrice64.weakDirection` has the same axiom list and an explicit upstream six-face inequality as a premise. Its eight-module cold build took 122.39 CPU seconds. [Combined Lean source](censuscheck/Aperiodic64.lean) · [41-module axiom log](censuscheck/umbrella.json) · [Direction theorem axiom log](global/price-kernel.json)

The original stage-53 ledger was replayed again and returned 3,521 residual canonical types for the specified distance-two repair. The later A-specific exclusions of those 3,521 stay in force. That earlier closure and the present 39 formulas concern different classifications. [Original ledger inputs](../phase59/upstream/README.md) · [A-specific follow-through](../phase59/README.md)

The first six-cube enumeration used 22.71 CPU seconds across both sizes including compilation, followed by 15.71 for the canonical tables. Its two independent checks used 8.81 and 3.96 CPU seconds. The 23-command core replay took 100.16 wall seconds across its stages; generating the mask orbit table peaked at 1,360,304 KiB. The 39-formula C/LRAT/Lean replay used 74.36 CPU seconds, peaked at 669,864 KiB and reads 1,210,304 compressed proof bytes. The eight additional rank-two masks used 107.74 CPU seconds across four recorded runs and peaked at 931,376 KiB; the six subsequent integer Lean checks took 10.89 CPU seconds. Construction and rational-relaxation budgets are in their individual receipts. All work used local hardware.

The full A formula still has status **UNKNOWN**. Period rank zero, one and two remain possible in general A. In the regular branch with a 302-edge light facet only rank zero remains. No assumption on the heavy mask is made by the 169-edge direction-sum bound in its stated degree branch. B and C have not undergone general decision runs. Even after a proof of the small-direction conjecture, determining the unrestricted extremal number would still require addressing the direction-at-most-84 cases. The next decision model can fix any of the 20 complete lower facets, leave all fourteen opposite heavy holes free, and enforce compatibility of the shared crossing edges across cells.
