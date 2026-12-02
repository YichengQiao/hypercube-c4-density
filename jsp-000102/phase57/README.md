# Direction profile (88,85,85,85,85,85,85,85) on square syndromes of the eight-cube

**yicheng qiao · 3 December 2026**

We exclude this direction profile on **3,172 of 3,521** specified square-parity types. The 349 remaining indices are listed in the intersection audit. A graph with 683 edges and at most three edges in every square is still unknown. The current public interval is 682 to 683. [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Case ledger](extension/intersections.json) · [Versioned external sources](sources.json)

The 3,521 rows all have 53 even squares, minimum directional defect count nine, a 16+28 split along a minimizing axis, repair parameters (9,2), and transverse distance two, with the catalogue and earlier filters specified in the previous study. Indexing starts at zero. A four-cycle in a hypercube flips each coordinate an even number of times. A simple four-cycle must therefore alternate two different coordinates, and the remaining coordinates stay fixed. All 1,792 coordinate squares suffice to test an eight-cube witness.

| Disjoint group | Rows | Evidence |
|---|---:|---|
| Direction parity conflicts with profile A | 2,961 | Earlier physical parity and catalogue proofs in Lean. [Input and theorems](../phase56/profile/FiniteSummary.lean) |
| Empty squares would admit a transversal of at most four edges | 27 | Lean proves the physical implication for each row. The four-edge transversal exclusion is an explicitly imported native result. [Theorems and receipts](cover/README.md) |
| Row 401 | 1 | A physical 683-edge graph would give the local integer score at least 1. The maximum is 0. There is a Lean chain from an actual graph through its physical relabelling and all 99 local terms. An independent SAT formulation has a replayed DRAT/LRAT refutation. [Physical theorem](physical/Excludes401.lean) · [Canonical theorem](physical/Chart401.lean) · [Integer tables](spins/README.md) · [LRAT](rup/README.md) |
| Further actual-syndrome relaxations | 183 | Independently verified DRAT proofs, selected from the 532 as-yet unexcluded A-compatible rows. Each accepts all switch roles and imposes no direction profile. The common geometric inequalities have Lean proofs. The per-instance DIMACS construction and refutations in this batch use the native replay. [Coverage and manifest](extension/README.md) · [Offline certificate bundle](extension/certificates.zip) |
| Local model has an assignment | 349 | These assignments meet only the tested constraints. The full cube, the other slices, and the general direction-profile decision remain open. [Complete list](extension/intersections.json) |

For row 401 the score bound uses 81 independent physical edge bits. The largest elimination step keeps 11 neighboring bits, and the complete certificate checks 22,118 binary assignments to the successive elimination bags. The canonical graph theorem only uses `propext`, `Classical.choice`, and `Quot.sound`. The separate SAT formula has 20,739 variables and 40,646 clauses. A genuine 659-edge graph provides a positive control with the same syndrome. [Control graph](spins/control659.edges) · [Geometric identities](physical/Projection.lean)

## Seven-dimensional facets

Exact matching on two copies of a seven-dimensional cube represents the crossing problem. For fixed horizontal layers, the available crossing vertices must form an independent set in their common-edge graph. A maximum bipartite matching determines its largest size. The new library has 129 additional isometry classes. The complete new scan covers 361,519,872 compatible relative placements of 299+299 facet pairs. A known near example remains the only placement in this family supporting the requested 85 crossings and exactly one full square. [Reproduction and limits](layers/README.md)

A second calculation fixes the near example's 85 crossing vertices and only one 299-edge horizontal facet. The other facet is arbitrary. Ninety-one forced omissions leave 357 available horizontal edges. A packing of 59 pairwise edge-disjoint squares bounds this facet by 298. Deleting the appropriate horizontal edge of the near example attains 298 for either choice of the fixed side. [Lean proof of both sharp bounds](fixed-shore/Shore.lean) · [Packing witnesses](fixed-shore/packing.json)

Extending the 84 old crossings by **any one unoccupied position**, on either fixed facet, gives 88 charts. All 88 upper bounds are at most 682. The opposite facet remains completely free. Independent code checks each listed square and edge intersection. The 88-chart Lean proof uses compiled Boolean reflection. The two sharp bounds above have ordinary kernel proofs. [88 charts and trust boundary](shore-batch/README.md) · [Enumeration and data](shore-batch/charts.json)

## Rebuild and inspect

Use Python 3.11+ and the official Lean 4.19.0 distribution. The Lean target depends on the standard library alone. Run these commands from this directory in a new checkout. Each Lean driver uses an empty temporary object directory and reports its theorem axioms. [Locked Lean sources](lean-lock.json) · [Physical clean build](lean-cold.json) · [27-row cold build](cover/cold.json)

~~~sh
python -B replay.py --lean /absolute/path/to/lean --with-chart --receipt /tmp/q8-row401.json
python -B cover/replay.py --lean /absolute/path/to/lean --jobs 1 --receipt /tmp/q8-covers.json
python -B rup/replay.py --lean /absolute/path/to/lean
python -B fixed-shore/render.py
python -B shore-batch/verify.py
python -B shore-batch/replay.py --lean /absolute/path/to/lean
~~~

On Linux or WSL with GCC, the following commands recheck all 532 claims, including every clause of each local assignment and all 183 refutations. The ZIP includes the physical generator, locked input, verifier, and the C checker with its upstream license. No SAT solver or network is needed for replay. The local facet replay uses a C++20 compiler on x86-64 with POPCNT. Use the format-specific commands in the individual reports to reproduce discovery runs. Discovery used python-sat 1.9.dev25 and SciPy/HiGHS for the square-packing search.

~~~sh
unzip extension/certificates.zip -d /tmp/q8-certificates
python3 -B /tmp/q8-certificates/verify.py
python3 -B spins/replay.py --drat
python3 -B layers/standalone.py
python3 -B extension/intersections.py
python3 -B build_paper.py --output /tmp/q8-paper.pdf
~~~

The profile classification, unrestricted A DIMACS, and first 682-edge and one-square controls remain available in the preceding release. Its two general A probes stopped at 60 seconds each. No complete general A branch was closed by those probes. B and C await a full general decision on A. The public upper bound 683 is from the paper of Zhou and coauthors. No Lean theorem for that general upper bound is claimed here. [Earlier finite release](../phase56/README.md) · [Public upper bound](https://arxiv.org/abs/2611.27284v2)

Original code uses the repository MIT license. The manuscript uses CC BY 4.0. Previously published inputs and the DRAT checker keep their own notices. [Manuscript terms](../phase56/MANUSCRIPT-LICENSE.md)

