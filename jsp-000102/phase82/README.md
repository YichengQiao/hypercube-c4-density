# Repair components, 55 even squares and local exclusions for profile A

**yicheng qiao** · 4 December 2026 · [paper](paper.pdf) · [LaTeX](paper.tex) · [previous results, source versions and 53-defect ledger](../phase81/README.md)

The existence of a square-free 683-edge graph in the eight-cube remains undecided. The external upper bound 683 has not been imported into Lean. The 682-edge witness has been replayed on the actual vertices and squares, including negative controls. No prize submission or priority claim is made.

## Theorems and trust

| Paper | Lean name | Scope |
|---|---|---|
| 1 | Component82.components | Any graph, any axis, any nearest all-odd repair minimizing its edits on this axis. A separated partition of the edited sites into c pieces costs at least two extra crossing defects per piece. Two further nonnegative terms are retained. |
| 2 | Component82.equality and Rows82.flat | Rigidity at the one-piece bound, and the exact intersection size at zero vertical edits |
| 3 | Example82.family and Pack82.optimal | Each c from 1 to 16 occurs sharply on free graphs with 616–679 edges. Native Lean finite inputs and an independent check on vertex pairs |
| 4 | Fifty82.remaining | With 55 even squares a hypothetical 683-edge graph needs exactly 15 edits and at least five crossing defects on every axis. Conditional on the radius and three exclusion hypotheses |
| 5 | Forty82.range | Profile A, 51 heavy and 246 ordinary edges on an ordinary facet, columns 38 and 40. Each chamber misses 2–4 heavy edges. Conditional on previous inputs, local prices and the tight matching exclusion |

The standalone implications use only propext, Classical.choice and Quot.sound. The example and facet modules also list Lean.ofReduceBool. Printed axioms do not list explicit hypotheses. Neither a native program exit code nor a C-checked DRAT proof supplies the corresponding Lean hypothesis. No kernel proof of the aggregate finite exclusions is claimed.

## Coverage and cost

* [Radius](radius/README.md) and [distance at least 17 with minimum at least five](mid/README.md) were rebuilt in 18.26 and 302.08 CPU seconds. The latter eliminated 18,783 new isometry classes.
* [Small crossings](high/README.md) covers one and three at distance 17 and three with a preferred vertical edit at distance 15. It includes all 255 checked DRAT tails and their formula regeneration. The short proof and catalogue replay used 23.93 CPU seconds. See the report for discovery and full-pass times.
* At distance 15 and zero vertical edits, [one](unit/README.md) and [three](three/README.md) processed 10,545 and 445,001 terminal words. Geometry plus density used 725.74 CPU seconds. The [independent audit](three/audit.json) of every root-table entry used another 22.75 CPU seconds.
* The [conditional A restriction](forty/TIGHT.md) rules out chamber hole multisets 1444, 2236, 2245 and 2335. Possible multisets are 2344 and 3334. The seven additional placements used 877.11 CPU seconds including host time. The six device-assisted sweeps used 638.09 elapsed seconds. The earlier [1444 sweep](forty/README.md) was separate. The complete replay has a CPU-only route.
* The [controls](checks.json) include the original phase53 ledger, original and malformed graphs, lower-dimensional model tests, sharp examples, radius, proofs, geometry and final A decisions. These repeated checks overlap the above costs. Times are measured components, not a project total. No paid resources were used.

## Physical A model

Use the [unrestricted physical model and symmetry proof](../phase80/WHOLE.md) and [phase 81](../phase81/decision.json) for A without the D=55 restriction. Here [decision82.py](decision82.py) handles the residual D=55 case. It adds one edit bit per edge. The two parity bits on each square must be opposite, so flipping the edit bits makes every square odd. Require exactly 15 edits and at least five even squares per direction. Every surviving graph has such an extension under the external premises of Theorem 4. Any automorphism used to normalize the graph transports a repair with it. Neither the repair nor any layer is normalized independently. Conversely, forgetting the edits leaves an actual instance of A. The graph variables allow even squares with zero or two edges.

The new truth-table comparison exhausts 875 ordered profile/count pairs in dimension three under the auxiliary conditions of a three-edit repair and at least one crossing per axis. Exactly 134 are feasible. [A at 55](decision.json) returned UNKNOWN at 120,001 conflicts, with 33,022 variables, 217,896 clauses, 6.57 CPU seconds including setup and 141,860 KiB peak RSS. No complete proof or reliable proof-size forecast resulted. The main open cases are distance 15 at D=55, and all odd D≥57 permitted by earlier bounds. The other profiles also remain open. Counts of even squares impose no immediate bound of 84 on edge counts.

## Clean builds

Use tag q8-components-v1. Run from this folder with Lean 4.19.0 commit 6caaee842e94. The standard library is sufficient. The [single-file log](lean-main.json) and [modular log](lean-all.json) identify sources and list printed axioms. The modular output path must be new.

~~~sh
python3 -B verify82.py
python3 -B main82.py --lean lean --receipt /tmp/one82.json
python3 -B ../phase76/build76.py /tmp/full82 --lean lean --receipt /tmp/log82.json
for n in 76 77 78 79 80 81 82
do
  python3 -B ../phase$n/last$n.py /tmp/full82 --lean lean --receipt /tmp/log82.json || exit 1
done
~~~

For a minimal kernel-only check, copy Standalone.lean to an empty directory and run `lean -j1 -DwarningAsError=true Standalone.lean`. For native work use Linux/WSL, C++20, x86-64 with POPCNT, AVX2 and BMI2, Python 3.11+ and the [previous environment](../phase80/README.md). The SAT pilots need python-sat with CaDiCaL 1.9.5. To emit the physical formula, run the following. Only use --record in a disposable checkout to repeat the budgeted solve.

~~~sh
mkdir -p /tmp/a82
python3 -B decision82.py --emit /tmp/a82
python3 -B check82.py
python3 -B build_paper.py
~~~

For complete native searches use the individual commands in the linked reports, including both layer generators, density sweeps and the independent audit. The short checks omit several searches. [release-files.json](release-files.json) pins the release and predecessor inventories. Latest source checks are in [sources.json](../phase81/sources.json).
