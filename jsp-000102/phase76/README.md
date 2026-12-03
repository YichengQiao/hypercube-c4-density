# The sharp two-deletion bound for the eight-cube

**yicheng qiao · 3 December 2026** · [Paper](paper.pdf) · [TeX](paper.tex) · [Single-file proof](Standalone.lean)

If a square-free graph on the eight-cube has 683 edges, then on **every** coordinate cut at least three original edges must be deleted to make all squares within the two shores odd, even when arbitrary additions are allowed. The maximum with at most two deletions available on some cut is **682**. Crossing choices are arbitrary and kept fixed through the repair. There is no assumption about the direction counts or the optimality of an external catalogue.

The unrestricted maximum remains 682 or 683. The conjecture that some direction has at most 84 edges at size 683 remains open. See [primary sources and versions](sources.json) and the [external upper bound](https://arxiv.org/abs/2611.27284v2). We have no complete Lean replay of that upper bound and no 683-edge witness.

## Reproduce the main theorem

Take [Standalone.lean](Standalone.lean) alone into an empty directory with Lean 4.19.0 (commit 6caaee842e94). Run `lean -j1 -DwarningAsError=true Standalone.lean`. Only Std is imported. Both `#print axioms` commands return exactly `[propext, Classical.choice, Quot.sound]`. The file includes the 682-edge construction. No solver outcome enters this proof.

For the modular build start at this directory in a fresh checkout of tag `q8-three-deletions-v1` preserving LF. Supply the absolute path to the Lean executable if necessary. Use a destination that does not exist yet.

~~~sh
python3 -B verify76.py
python3 -B main76.py --lean lean --receipt /tmp/q8-main.json
python3 -B build76.py /tmp/q8-76 --lean lean --receipt /tmp/q8-full.json
python3 -B last76.py /tmp/q8-76 --lean lean --receipt /tmp/q8-full.json
~~~

The last command compiles the supplementary results and the original direction-count and edge-list controls. [Main log](lean-main.json) · [Full log](lean-all.json) · [SHA-256 inventory](release-files.json). On Windows the single file used 44.875 CPU seconds and 1,087,700 KiB peak. All 184 modules used 780.767 CPU seconds and 867.683 summed wall seconds. Peak for one process was 4,767,740 KiB in the older edge-list check. These are measured runs, excluding development work.

| Paper | Lean declaration | Scope |
|---|---|---|
| 1 | `Sharp76.threeDeletions`, `Sharp76.sharp`, `Original76.sharp` | Physical graphs. The last theorem links the earlier graph type. |
| 2 | `Budget76.cost` | Every repair, even if it creates vertical four-cycles. |
| 3 | `Sectors76.identity`, `Sectors76.bounds` | Exact congruence on both parities of each shore. `Shortcut76.disjointImpossible` verifies the alternate finish. |
| 4 | `Outside76.exactMax` | [247 subsets](outside/) of at least two frozen columns of one 679-edge graph. Uses `Lean.ofReduceBool`. |
| 5 | `Facet76.three` | Conditional on finite inputs including two new [native exclusions](facet/). Also uses compiled evaluation. |

The [three-deletion restrictions](next/) have a separate written proof. In particular, the exclusion of five additions is not a Lean theorem. The [two-column bound](lp/) has a geometric proof and independently checked local and aggregate arithmetic in Lean. The incidence identities connecting this arithmetic to actual graphs remain on paper.

## Profile A and the historical defect ledger

[Q8Directions.counterexample_profile](../phase56/formal/DirectionProfile.lean) gives the three profiles (88,85⁷), (87,86,85⁶) and (86³,85⁵). The original [edge-level encoding](../phase56/decision-a/) maps every A graph by a permutation of the axes putting its unique heavy column first. This permutes the full square list. The present pilot takes the [Hall-normalized model](../phase75/global/) and adds only the six-mixed-pair floor on each of the seven heavy/light axis pairs. The new floor holds for every A graph. A selector implies that the two edge bits differ, and any six mixed pairs supply six selectors. The earlier normalization preserves profile existence and can change the isomorphism class. It is used only for global existence. The generated CNF compiler has no full Lean equivalence proof.

The [pilot](decision.json) used 22,820 variables, 156,219 clauses, 3.936 CPU seconds and 102,216 KiB peak. Both solvers returned UNKNOWN with 80,000 conflicts requested each. No branch was closed by this run. Profiles B and C have no new full runs. Independently, at the A-facet counts (51,247,38), splits 4+9 and 5+8 are excluded by external enumeration. The remaining 6+7 split has totals 102+107, 103+106 or 104+105. The three sweeps used 268.10 CPU seconds and 272.64 elapsed seconds with a local GPU. See [coverage and sample CPU rerun](facet/). Other A facets remain subject to earlier restrictions.

[Control output](controls.json) replays the original 682 positive, negative examples, all small-cube controls and the 3,521 canonical types at D=53, minimum 9, shores 16+28, (l,s)=(9,2), distance two. See the [earlier A-only exclusions](../phase58/) and [coverage audit](../phase59/). That result combines 2,961 parity exclusions, one physical Lean case and 559 native refutations. We do not claim a new full Lean closure of this catalogue.

## Optional Linux checks

~~~sh
python3 -m pip install -r requirements.txt
python3 -B check76.py
python3 -B decision76.py --emit /tmp/q8-cnf
python3 -B build_paper.py --output /tmp/q8-paper.pdf
~~~

Use a Python environment with the pinned packages, a C++ compiler and pdfLaTeX. [Check log](checks.json). The default decision command reconstructs and hashes the formula. To repeat the bounded solve use `--record` in a scratch checkout. The facet ledger checks stored receipts. A new CPU/GPU scan needs the separate [replay instructions](facet/). The main proof needs none of this software.
