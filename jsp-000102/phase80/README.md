# Repair costs and the 18+26 restriction in the eight-cube

**yicheng qiao** · 4 December 2026 · [Paper](paper.pdf) · [TeX](paper.tex) · [Sources and review times](sources.json)

**Size 683 is undecided.** [Full-profile decision and coverage](WHOLE.md) · [One unconditional kernel certificate](kernel/README.md) · [All ten rows of the 16+28 split](three/README.md).

 Neither profile A nor the proposed direction bound of 84 has been established. We found no 683-edge witness. The public upper bound of 683 remains external to Lean. The lower bound of 682 is an earlier construction, checked again here.

## What was proved or computed

| Domain | Result | Evidence and limits |
|---|---|---|
| 53 even squares and least directional defect count 9 | Only 18+26 remains on every minimizing axis, with smaller-facet repair size 4, 5 or 6 | [Three-edit exclusion](copy/README.md), [27 remaining tuples](split.json). Remaining80.split gives the conditional numerical conclusion |
| Raw parity word 491, all profiles, at least 683 edges | Impossible. At exactly 683 the canonical chart and its full physical orbit are covered | Physical57.Row491.excludes_atLeast and Physical57.Row491.canonical_orbit_excludes, proof from edges without external exclusions |
| All 16+28 splits at 53 even squares with least directional count 9 | Ten rows excluded combining earlier results with the two- and [three-position](three/README.md) calculations | Slice80.rows, Slice80.projected and Slice80.finish. Physical normalization, eight earlier exclusions and the two new coverage and rejection premises are external |
| Arbitrary physical graphs | Short horizontal cuts, exact savings identity and two inequalities comparing four repairs | Savings80.price, Pair80.sums, Split80.variation, kernel proofs |
| Square-free graphs of size 683 | Sum of the eight horizontal repair costs at least 88, and at least 98 if a triple sums to 30 | Total80.bound, conditional on seven named inputs |
| 53 even squares, least directional defect count 9, shores 16 and 28, parameters (9,2) | No survivor on 8,161 distinct parity types, including the specified 3,521 residual types, without ordering the directions | [Native calculation](ledger/README.md), five overlapping lists. Ledger80.closest and Ledger80.exclusion give the physical reduction. Catalogue coverage and ensemble rejection are external |
| 53 even squares | Every closest 15-edit repair is connected through squares, and minimum loss is 1, 2 or 3 | [Connectivity](broad/README.md), [zero-loss exclusion](connected/README.md), external. Defect80.edge gives the pure upper restriction. Ledger80.minimumLoss uses the no-zero hypothesis |
| Profile $(88,85^7)$, one facet with 51 heavy and 246 ordinary edges | No two ordinary counts of 38. With 38 and 39, the rest are at least 41 | [Enumeration and matching](facet/README.md), Facet80.unique and Facet80.gap conditional on catalogue and matching inputs. Independent CPU and GPU scans share a geometry generator and exact matcher |
| Same facet with minimum 38 | 11 of 23 previously open spectra remain. With a 39 only (38,39,41,42,43,43) survives | [Each spectrum and result](branches.json), [symmetries and CNF](BRANCHES.md). All 13 SAT trials UNKNOWN. [Additional sweeps](extra/README.md) then independently removed two of those 13. Remaining80.tail is the conditional arithmetic deduction. [Final 11 cases](extra/ledger.json). Other facets outside scope |

The input graph may have even squares. Only its auxiliary odd repair must have odd parity everywhere. The prior [A decision model](../phase77/decision77.py) remains open. The first control below replays the phase 53 ledger, 682-edge witness, negative examples, phase 43 direction model and low-dimensional controls. The modular build covers Q8Directions.counterexample_profile, Q8Certificate.atLeast682 and Q8Certificate.plus08_hasCycle. B and C await an A decision.

### Construction pilot

Cut the [previous 682-edge graph](../phase76/outside/best.edges) along axis 7. Its 84 joins leave 598 horizontal edges with counts 88 and six 85s. The [walk](walk.py) tests new physical layers directly without requiring membership in any seven-cube catalogue. Legal single exchanges or switches at pairs of adjacent vertices preserve the combined edge count. The switches can change the profile. At every trial the intersection matching and a vertex cover of equal size certify the maximum number of joins. The [sample](walk.json) visited 2,924 distinct labelled horizontal pairs, including 413 with the counts required by A. The best join count was 84. Runtime was 5.871 CPU seconds. This is a heuristic, with neither exhaustive coverage nor a claim that the samples are nonisomorphic.

### Proof obligations in Total80.bound

The dependencies are explicit in [the theorem](Total80.lean). Repair choices obey the horizontal parity and unchanged-direction requirements. The all-profile arguments use the earlier universal [distance floor](../phase77/prior/39.md), the exclusions for ties in [phase 79](../phase79/README.md), [projection and overlap tests](roles/ZEROPLUS.md), [pendant elimination](roles/SUM.md), [small pivots](mixed/TEN.md), [singletons](roles/SINGLE.md) and [two short cuts](two/README.md). The exact predicates are low, excluded, scarce, noPendant, smallPivots, starTest and pairTest. Native tests are evidence for these hypotheses. Axiom printing alone does not discharge them. [Snapshots](prior/) preserve the explanations of earlier finite inputs. Relative references inside snapshots refer to their original locations. Earlier computations are only partially packaged.

## Reproduce from a fresh checkout

Start in this directory of tag q8-repair-total-v1. Use Lean 4.19.0 commit 6caaee842e94 and Python 3.12. No Mathlib or Lake package is required. To build the core independently copy only Standalone.lean to an empty directory and run `lean -j1 -DwarningAsError=true Standalone.lean`. The checked source is regenerated from individual modules by bundle80.py. All published build commands require Python assertions.

~~~sh
python3 -B verify80.py
python3 -B main80.py --lean lean --receipt /tmp/one80.json
python3 -B ../phase76/build76.py /tmp/full80 --lean lean --receipt /tmp/log80.json
python3 -B ../phase76/last76.py /tmp/full80 --lean lean --receipt /tmp/log80.json
python3 -B ../phase77/last77.py /tmp/full80 --lean lean --receipt /tmp/log80.json
python3 -B ../phase78/last78.py /tmp/full80 --lean lean --receipt /tmp/log80.json
python3 -B ../phase79/last79.py /tmp/full80 --lean lean --receipt /tmp/log80.json
python3 -B last80.py /tmp/full80 --lean lean --receipt /tmp/log80.json
~~~

The path /tmp/full80 must initially be absent. The Windows [single-file log](lean-main.json) records 147.797 CPU seconds. The [284-module log](lean-all.json) records 1,003.934 CPU seconds, 1,098.917 summed elapsed seconds and a maximum of 4,767,916 KiB for one process. Total80.bound printed `[propext, Classical.choice, Quot.sound]`. Ledger80.exclusion printed `[propext, Quot.sound]`. The facet implications additionally inherit Lean.ofReduceBool. See the logs for the exact lists.

For the native replays use x86-64 Linux with g++ supporting C++20. See the facet instructions for optional acceleration. Install the pinned packages in a virtual environment. pdfLaTeX is required only for the paper.

~~~sh
python3 -m pip install -r requirements.txt
python3 -B check80.py /tmp/check80.json
python3 -B walk.py
python3 -B whole.py --emit /tmp/profileA.cnf
python3 -B ../phase59/charts/merge.py
python3 -B three/replay.py
python3 -B copy/replay.py
python3 -B extra/replay.py --full
python3 -B kernel/replay.py --lean lean --receipt /tmp/kernel80.json
python3 -B build_paper.py --output /tmp/paper80.pdf
~~~

The [16 controls](checks.json) used 207.105 CPU seconds and include the ledger calculation. The default facet test checks leaves and inventories. Full scans have separate [commands and timings](facet/README.md), including 483.90 CPU seconds across the recorded runs. The bounded SAT trials used 25.953 CPU seconds with peak RSS 126,744 KiB. The default SAT control reconstructs the formulas and checks hashes. It does not rerun the trials. These costs exclude construction of earlier catalogues and development trials. No paid computing was used.

The 3-site [cold replay](three/replay.txt) took 138.277 CPU seconds and at most 168,856 KiB per child. The [independent overlap replay](coverage.txt) took 6.456 CPU seconds. A second run of the sixteen controls from the release directory took 222.456 CPU seconds. The whole A pilot used 5.144 CPU seconds and both solvers returned UNKNOWN. The [32-module Lean build](row491.json) used 402.954 CPU seconds, 404.348 wall seconds and at most 4,808,704,000 bytes in one process. It is separate from the 284-module log. Two additional CPU matching sweeps took 521.60 CPU seconds plus 17.69 seconds of preparation. The independent [copied-chart replay](copied.txt) used 309.174 CPU seconds and at most 161,336 KiB per child. It retains one candidate at depth 20 in an already studied split, which closes at depth 60. The final scope supersedes intermediate counts in facet/, ledger/, three/ and BRANCHES.md.

[File hashes](release-files.json) cover the exported phase, including build logs, and selected upstream inputs. Native replay logs are not Lean or LRAT certificates.
