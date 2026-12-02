# Direction profile A in the eight-cube

**yicheng qiao · 3 December 2026**

A square-free 683-edge graph whose smallest direction contains at least 85 edges must have one of three sorted profiles. For profile A, with counts 88, 85, 85, 85, 85, 85, 85, 85, the study excludes **2,961 of the 3,521 specified square-parity types**. The parity test leaves 560 types. The full A instance returned UNKNOWN. The unrestricted maximum remains 682 or 683. [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Direction classification](formal/DirectionProfile.lean)

## Why 2,961 types close

Each pair of directions partitions its 256 incident direction edges into 64 squares. The parity of the number of even squares equals the parity of the sum of the two direction counts. In profile A this gives exactly 7 odd plane families. Exactly 2,961 ledger entries have 15. The Lean proof checks physical edges and faces and permits arbitrary permutations of families and of squares within a family. The complete-syndrome catalogue was constructed in earlier work. Its scope is 53 defects, minimum directional incidence nine, a 16+28 facet split, repair sizes (9,2), and transverse distance two. [Batch theorem](profile/BatchCatalogue.lean) · [Physical adjacency-list statement](profile/FiniteSummary.lean) · [Independent square audit and surviving indices](profile-audit/result.json)

The first single-type test was zero-based row 353. The represented and canonical forms both exclude A in Lean. An explicit, square-free 667-edge example realizes the represented syndrome. For arbitrary direction counts, the separate proof for this row invokes an earlier native four-edge transversal exclusion. The hypothesis is visible in the Lean statement. The 3,521-row native depth-22 sweep is exploratory evidence for arbitrary direction counts. [Canonical and labelled A proofs](ledger/ProfileLink.lean) · [Conditional all-direction result](ledger/Canonical.lean) · [667-edge control](ledger-control/row353-control.edges)

## Checks and certificates

From this directory use Python 3.11 or later and the Lean 4.19.0 standard distribution. The full command checks pinned inputs and compiles each Lean source in an empty directory, using one compiler thread. The build imports only freshly generated project modules and the Lean standard distribution. The log includes the kernel's axiom report. [Dependency and input lock](proof-lock.json) · [Clean build log](lean-build.log)

~~~sh
python -B formal/generate_pair.py
python -B ledger-control/control.py
python -B profile/catalogue.py
python -B profile-audit/check.py
python -B replay_lean.py --lean /path/to/lean --log fresh-build.log
~~~

To compile the manuscript, run `xelatex paper.tex` twice with the Latin Modern fonts installed. The original code is MIT-licensed. The manuscript is CC BY 4.0. The included table for Minamoto's earlier witness retains its upstream data license. [Manuscript license](MANUSCRIPT-LICENSE.md) · [Upstream data notice](formal/Minamoto-LICENSE.txt)

The full physical DIMACS instance for A includes all 1,792 square clauses and exact counts. Generation uses Python's standard library. The stored compressed formula is checked against the regenerated uncompressed bytes. A solver result claiming satisfiability still needs its 683 physical edges checked against every real square. [Model generator](decision-a/model.py) · [DIMACS](decision-a/type-a.cnf.gz) · [Two 60-second probe receipts](decision-a/compact-60s.json) · [Strengthened model receipt](decision-a/parity43-60s.json)

~~~sh
python -B decision-a/model.py --emit type-a.cnf
~~~

Exact matching on 515,645,184 spectrum-compatible placements in the specified library of 11,115 seven-dimensional layer types found a maximum of 84 vertical edges. A 44-edge matching and a 682-edge physical witness establish that optimum in Lean for one labelled pair of layers. Adding edge (39,167) gives an A-profile 683-edge graph with exactly one four-cycle. Its four vertices are 37, 39, 167, 165. [Layer search receipt](layers-a/pool.json) · [Kernel proof for the fixed pair](formal/FixedPair.lean) · [One-square negative control](formal/SingleSquare.lean)

The independent batch build measured 160.75 CPU seconds and 158.11 seconds elapsed with at most 2.97 GB peak working set per process. The separate native replay completed 23 checks in 59.20 CPU seconds and 29.97 seconds elapsed with two concurrent jobs. The native archive includes earlier research inputs held for local use. The public proof package includes the sources and data for the new kernel results and the complete standalone A formula. The public upper bound 683 is attributed to Zhou et al. [Batch build receipt](profile/batch-receipt.json) · [Native check receipt](package/native-replay.json) · [Zhou et al., v2](https://arxiv.org/abs/2611.27284v2)
