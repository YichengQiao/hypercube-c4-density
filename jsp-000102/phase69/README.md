# Coordinate sections of direction profile (88,85⁷) of the eight-cube

**yicheng qiao · 3 December 2026.** Any square-free graph with profile A must have at least three missing heavy edges in every one of the 84 six-cubes obtained by fixing two light coordinates. If selected sides of two different light coordinates each have twelve heavy holes, their intersection has four or five. **At most two light directions have such a side. Thus at least five have 13 through 27 holes on either side.** In the 246+264 case the four–eight split described below is excluded even with the entire opposite shore free. The eight-dimensional maximum remains 682 or 683. [Paper](paper.pdf) · [TeX source](paper.tex) · [Source versions and UTC review](sources.json)

The heavy direction in A has 88 edges and the other seven have 85 each. A hole is a missing heavy edge at its ordinary-coordinate address. A light-axis cut leaves 598 edges in the two seven-dimensional shores. The preceding sharp seven-cube bounds give 12 to 28 holes on each shore. For a twelve-hole near shore the six ordinary edge counts on the two sides sum respectively to 246+264, 247+263 or 248+262. Each case allows arbitrary square occupancies from zero to three. [Sharp seven-cube bounds](../phase68/README.md)

| Scope | Result and evidence | Lean coverage |
|---|---|---|
| Every six-cube, a designated axis with 32−k edges | Sharp maximum in its other axes for every k from 0 to 32, with [33 endpoint lists](quarter/README.md) | `Quarter69.exact` has four named external upper-bound inputs. Its explicit constructions are unconditional |
| Every A graph, all 84 cells from any two light cuts | A two-hole prism forces the exceptional high common graph to have both an independent set of 20 sites and a matching of 13 on 32 sites. [196 terminal matchings and census](thin2/README.md) | `ThinData69.all_terminals` proves the 19-site ceiling for every one of the 196 explicit pairs, using `Thin69.matching13`. The catalogue coverage and its physical application are specified in the branch report |
| Two twelve-hole sides, all ordinary columns equal to 85 globally | The four six-cube prices allow intersection 3, 4 or 5. At 3 one interface needs 42 joins and allows at most 40. A 296-edge seven-cube attains 40. [Physical interface and independent refutations](overlap3/README.md) | `Paper69.twoTwelves` proves the overlap restriction on arbitrary physical graphs using the four uniform small-cube bounds and marked six-cube census coverage. `Marked69.sharp` establishes attainment of 40 joins. [Formula and formal statements](quadrants/README.md) |
| Any three signed light coordinates | The three-direction exclusion leaves at most two twelve-hole axes. From 420 count tables to 109 and then zero by 120 signed CNFs and an oriented degree statistic. [Full argument, coverage and replays](threecuts/README.md) | `Triple69.noCompatibleRow` combines `Holes68.Three247.noAssignment` and `Moment69.excludes`. Physical coverage and formula semantics of this 120-case bank are external. [Ready-to-compile Lean and LRAT](threecuts/lean-source.zip) · [Clean build](threecuts/bundle-cold.json) |
| Any four signed light coordinates | At most three directions have twelve-hole sides. Compression from eight triple counts to sixteen four-axis cells gives capacity at most 246 against a demand of 255. [Geometric proof and arithmetic kernel](fivecuts/README.md) | `FourCuts69.noFour` on 128 Boolean hole positions takes the single and double margins and three- and four-coordinate capacity inequalities as inputs. Separate [clean log](fivecuts/receipt.json) |
| Twelve holes, 246 ordinary near edges, a 38-edge ordinary column | Cutting along this column, 4+8 is impossible. All 3,648 actual normalized near graphs, the complete possible far 132-edge layers and all 85 joins are covered. [Complete eight-shard calculation and independent terminal](matching/README.md) | `Join69.squareFree_iff_three` is the physical joining equivalence; prism and matching coverage are native |
| Twelve holes, 247 ordinary near edges | 21 candidate ordinary spectra. Nine impossible, ten actual near shores, two spectra open even as single shores. In a square-free seven-cube a direction with at least 52 edges and six others of at least 41 force all six to be exactly 41. [Exact spectra and remaining rows](middle/README.md) | `Holes68.Tight69.noPhysicalBoard` excludes all 87 physical representatives of (41,41,41,41,41,42) on the second encoding. [Single case, expanded Lean sources and signed LRAT bundle](terminal87/README.md). Shape coverage and the eight other spectra use the native census |
| Twelve holes, 248 ordinary near edges | All 300-edge seven-cubes with a 52-edge direction are odd on all squares. Exactly 74 isometry classes, 5,529,600 labelled graphs at a fixed heavy direction. All six ordinary cuts split the holes 6+6; both heavy sheets have 124 ordinary edges. Every other A light-axis cut has 13–27 holes per side, improved to 15–25 for a 44-edge near column. [Classification and dual encodings](near248/README.md) · [Balance and periods](balance/README.md) | `Atlas69.physical` checks all 74 representatives, `Balance69.balanced` and `Balance69.otherCuts` check the indicated geometry and arithmetic. Complete enumeration and all isometry orbits are externally replayed |
| Unrestricted decision on A | The full model has 1,024 physical edges and 1,792 actual squares. Adding the 21 four-room inequalities and the two new exclusions produces 16,496 variables and 81,630 clauses. Two bounded solvers returned UNKNOWN. All 74 unrestricted far-shore/join tests for the classified near roots also returned UNKNOWN. [Full A encoding and coverage](quadrants/README.md) · [74 direct trials](full248/README.md) · [Fractional and augmented-layer tests](extensions/README.md) | No eight-dimensional refutation or 683-edge graph was obtained |

### Lean statements in paper order

- Theorem 1 corresponds to `Quarter69.exact`.
- Theorem 2 corresponds to `Paper69.twoTwelves` and the balanced-side implication `Lift69.uniqueTwelve`.
- Theorem 3 corresponds to `FourCuts69.noFour` on the 128 projected hole positions.
- Theorem 4 corresponds to `Triple69.noCompatibleRow` on the 109 count tables. The eight-dimensional conclusion additionally uses the documented projection and physical-to-formula arguments.
- Theorem 5 corresponds to `Balance69.balanced`, `Balance69.sheets` and `Balance69.uniquePeriod` on the complete list of representatives. The completeness proof uses native programs.

### What remains open

In the 246+264 branch, a 38-edge ordinary column can still split the twelve holes 5+7 or 6+6. Larger minimum ordinary columns also remain. In 247+263, the ten actual near types need joint completions; two further spectra, (40,40,41,41,42,43) and (40,41,41,41,42,42), lack even a near witness. In 248+262 the far side must supply 36 heavy edges and all eight direction totals must agree. Every near isometry extends to the whole eight-cube by applying it to the opposite shore and joining edges. The direct 74-case threshold experiment closed zero cases. A separate run on each residual two-twelve case (4 or 5 shared holes) used two solvers with 45,000 requested conflicts each. All four answers were UNKNOWN. [Both conditional formulas and their exact budgets](twins/README.md) The earlier phase68 sweep excluded 512 odd near words (128 classes) for a different hole set. They have 298 edges and belong to 246+264. Its far side was unrestricted. A graph with no twelve-hole side remains possible. A remains open, and the general B and C decision runs still await completion of A.

In `Q8Directions.counterexample_profile`, eight entries at least 85 sum to 683, leaving a partition of three after subtracting 85. A low direction in every 683-edge example, if eventually proved, would still allow a 683-edge graph with such a direction. The original 682-edge certificate, its four-cycle negative controls, the complete labelled A model and its low-dimensional controls were rerun. A simple four-cycle in a cube alternates two coordinates, hence every four-cycle is a coordinate square. The public upper bound 683 is due to Zhou and coauthors. Previous replay reconstructed the Q8 flag matrix and linear query, checked the Q4 maximum and 27 local Q6 refutations. A Lean import of their complete upper-bound argument is outstanding. [Physical A symmetry/encoding and controls](../phase56/decision-a/README.md) · [Upper-bound replay boundary](../phase61/upper/prior/README.md) · [Zhou et al., arXiv v2](https://arxiv.org/abs/2611.27284v2)

The historical phase53 ledger again gives 3,521 canonical types at D=53, minimum directional defect 9, the 16+28 split, (l,s)=(9,2) and distance two. The earlier complete A exclusion on this catalogue combines 2,961 parity rejections, the physical Lean row 401 and 559 verified native refutations. The exclusions at other parameters have their own domains. [3,521-type coverage and proof boundary](../phase58/README.md) · [Ledger and control output](native-clean.json)

### Reproduce from a fresh checkout

Use the Linux/WSL toolchain with GCC/G++ (C++20 and BMI2), Python 3.11+, pdfLaTeX and Lean 4.19.0 at commit 6caaee842e94. All physical proofs and imported source versions are pinned. Discovery of a fresh SAT trace is optional. The native replay may take several minutes on one core.

~~~sh
git clone --depth 1 --branch q8-twelve-facet-catalogue-v1 https://github.com/YichengQiao/hypercube-c4-density.git
cd hypercube-c4-density/jsp-000102/phase69
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
elan toolchain install leanprover/lean4:v4.19.0
export LEAN="$(elan which lean)"
python3 -B clean.py --lean "$LEAN" --receipt /tmp/q8-69-lean.json
python3 -B fivecuts/replay.py --lean "$LEAN"
python3 -B threecuts/replay.py --receipt /tmp/three-native.json
python3 -B threecuts/bundle.py --lean "$LEAN" --receipt /tmp/three-lean.json
python3 -B checks.py --receipt /tmp/q8-69-native.json
python3 -B terminal87/prove.py --first --lean "$LEAN"
python3 -B terminal87/prove.py --lean "$LEAN"
python3 -B quadrants/full_a.py --sharp
python3 -B full248/extend.py
python3 -B build_paper.py --output /tmp/q8-69-paper.pdf
~~~

The alternate proof banks and the geometric census have separate dependencies and provenance. The local reports document all additional standalone commands. The repository's MIT license covers the original code and CC BY 4.0 covers the manuscript. Upstream data and checker terms remain as attributed in the repository. [Lean source lock](lean-sources.json) · [Single-pass 45-module clean build and axioms](public-build.json) · [Development build](lean-clean.json) · [Native replay and controls](native-clean.json) · [File hashes](release-files.json) · [Manuscript license](../phase56/MANUSCRIPT-LICENSE.md)

### Resource accounting

The single-pass cold build from the prepared public tree compiled 45 source modules from 50 locked inputs in 217.092 CPU seconds. The separate two-module margin proof used 4.719 CPU seconds. The 23-job native replay took 332.204 CPU seconds, 400.857 seconds summed elapsed time and 288,904 KiB peak child RSS. The first development build failed to resolve embedded inputs and was restarted with absolute source paths, costing about 190 additional CPU seconds. Two interrupted Lean development jobs used about 70 and 157 seconds. A successful development build with repeated dependencies is recorded separately. The independent 87-case expanded source archive is 4,413,458 bytes. A fresh extraction and Lean-only build of its 15 modules used 49.203 CPU seconds. [Lean-only log](terminal87/lean-only.json)

The complete additional native replay for the three-direction result passed ten checks in 11.149 CPU seconds. Its 3,410,862-byte archive has 14 Lean modules, including the 120 formula certificates, the 109 count-table verification and the oriented degree check. A new standalone extraction took 36.984 CPU seconds and reached 608,692 KiB peak. The underlying terminal solve took 9.021 CPU seconds. Converting the stored traces to LRAT and checking their formula proofs in Lean took 33.126 CPU seconds. [Triple-direction summary](threecuts/README.md)

The 246+264 discovery shards used 156.269 single-core seconds, and the two final algorithms used 11.861 and 0.716. An accidental duplicate runner added 41.709 CPU seconds and part of a third job with unrecorded duration. The 248-shore physical decisions used 26.214 CPU seconds; the five even-square proofs took 1.266. An added membership cross-check used 31.697, exceeding the remaining portion of the initial 60-second pilot budget. The middle study used about 56 CPU seconds. The separate physical Lean run on 87 representatives used 49.570 CPU seconds and peaked at 701,092 KiB. The 74 direct eight-cube trials used 14.849 CPU seconds, with a separate full repeat at 15.004. The 196-pair double-hole checks used 0.342 CPU seconds. Logs distinguish discovery, repeated checks and end-to-end replays, so these timings overlap in scope. All computation used local hardware.
