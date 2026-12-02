# Two repair obstructions for direction profile (88,85,85,85,85,85,85,85) in Q8

**yicheng qiao · 3 December 2026**

Under the 53-even-square, minimum-nine, 16+28-facet normalization at distance 15, profile A is excluded throughout the two-point vertical-shore case `(l,s)=(9,2)`. The union over all shore distances contains **8,161 distinct syndromes**. For `(8,3)`, an A counterexample must have at least two adjacent vertical positions. All **67** parity-compatible types from independent three-point shores have separate refutations. The full A formula remains UNKNOWN, and the extremal number is still 682 or 683. [Paper](paper.pdf) · [LaTeX](paper.tex) · [Physical A decision and earlier runs](../phase56/decision-a/README.md) · [External bounds](https://arxiv.org/abs/2611.27284v2)

## Evidence

For unrestricted A, the new Lean theorem gives a geometric dichotomy. Coordinate isometries reduce its two alternatives to 65 seven-face CNFs and three tournament CNFs. All 68 are open after a bounded survey. The generator, coverage argument, recorded conflicts and exact DIMACS hashes are in the [global decision supplement](global-cases/README.md). The new 215 local refutations occur strictly inside the repair cases below.

| Claim | Scope and verification |
|---|---|
| Direction reduction | The eight excesses over 85 sum to 3. The kernel theorem [Q8Directions.counterexample_profile](../phase56/formal/DirectionProfile.lean) gives A, B or C. |
| All two-point shore distances | 5,439 adjacent and 7,022 distance-at-least-two face sets have exactly 4,300 common cube-isometry classes. Their union allocates 2,312 to earlier horizontal splits, 208 to four earlier parameter rows, 1,406 to the earlier distant frontier, 3,521 to the published residual, and 714 to the new adjacent residual. A parity admits 336, 50, 204, 560 and 148 in these groups. [Machine-readable accounting](charts/coverage.json) · [Previous 3,521](../phase58/README.md) |
| Last 714 two-point types | [Adjacent59.routes](formal/AdjacentRouting.lean) uses physical face-family parity to leave a list of exactly 148. Glucose generated 148 separate DRAT refutations, each replayed with the independently built C checker. No role or direction counts are fixed in the physical refutations. [Model, certificate and cost](decision/README.md) |
| Independent three-point shore | [Triad59.independent_cover](formal/Triad59.lean) shows on the actual 448-edge facet that all 12 horizontal switches lie in the three-star cut, with lower and upper disjoint. Of 17 independent triple orbits only (2,2,2) can supply 28 upper defects. The direct 36,816-placement enumeration leaves 6,912 A-parity placements and 67 inequivalent physical face sets. All 67 CNFs have native DRAT refutations. None of the 67 lies among the 8,161. [Physical geometry, certificates and decision file](triads/README.md) |
| All profile-A graphs | For each pair of 85-edge directions the four orthogonal six-faces contain 513 edges in total. In the resulting dichotomy, either a geometric edge of the 88-direction lies in at least seven dense six-faces, or the chosen quadrants form a regular tournament. In the latter case every light-normal facet has between 296 and 302 edges if the graph is square-free. The dense-six-face threshold is 129. The 88-direction edge can be absent from the graph. [Full argument, finite check and Lean boundary](global/README.md) |
| Construction | In 4,001 specified pairs of seven-facets with arbitrary horizontal deletions and 85 arbitrary crossing edges, the optimum is exactly 680. The 680-edge witness was checked against every square. The 131 additional one-fixed-facet neighborhoods and their cross-point restrictions are reported separately. [Construction and witness](construction/README.md) |

The earlier reductions to the repair radius, facet table and terminal exclusions have different verification histories. The historical support archive includes 26 clean replay jobs. It records the parts of the stage-50 primary scan and the earlier general arguments that are used by reference. The four-edge hitting-set input used by some historical native frontiers is documented there. The published upper bound 683 from Zhou et al. remains an external input for the endpoint problem. [Historical evidence and scope](upstream/SCOPE.md) · [Author archive and pins](../phase57/sources.json)

The cycle checker accepts the published 682-edge graph and rejects the 683-edge one-square control. Its common-neighbor count agrees with the enumeration of 1,792 squares. [Control inputs, hashes and outcomes](controls.json)

## Reproduce from the repository root

Use Python 3.10+, Linux or WSL, GCC/G++ with C++20 and POPCNT for the native historical code. The finite refutations need no solver or network to replay. Discovery versions using python-sat are optional. The two binary parts in `decision/` reconstruct the exact sealed ZIP in memory. Run with assertions enabled.

```sh
cd jsp-000102/phase59
python3 -B controls.py
python3 -B formal/generate.py
python3 -B charts/merge.py
python3 -B decision/replay.py
python3 -B triads/independent_shore.py
python3 -B triads/compare.py
python3 -B triads/decide.py
python3 -B triads/audit.py
python3 -B triads/replay.py
(cd global && python3 -B replay.py)
(cd global-cases && python3 -B charts.py && python3 -B model.py --check && python3 -B control.py)
(cd construction && python3 -B replay.py)
python3 -B upstream/replay.py
python3 -B upstream/primary.py sample
python3 -B replay_lean.py --lean /absolute/path/to/lean-4.19.0/bin/lean --receipt /tmp/q8-phase59.json
python3 -B build_paper.py --output /tmp/q8-phase59.pdf
```

The Lean driver copies every imported local module into an empty temporary directory, compares its SHA-256 to the lock, executes Lean with warnings as errors and prints the listed axioms. Lean uses the core libraries of v4.19.0. The recorded final run also names the exact Lean commit. [Source lock](lean-lock.json) · [Build log and axiom output](lean-cold.json) · [Toolchain](lean-toolchain)

The Lean theorems on direction counts, parity routing, star saturation and dense six-faces are distinct from the graph-to-CNF projection and the native DRAT checks. The manuscript associates a Lean full name to each numbered theorem. The full two branch exclusions combine those results with finite programs and proofs in the text. B and C have no new general exclusion in this release.

The 215 new native refutations used 138.460 CPU seconds to discover and 78.215 to replay. Their losslessly compressed archives total 56,503,696 bytes. The final combined Lean rebuild used 105.609 CPU seconds and peaked at 2,939,641,856 bytes for one process. The global dichotomy alone cold-builds with 681 MB. The upstream 26-job check, short global probes and exploratory attempts are itemized in the [cost record](costs.json).

