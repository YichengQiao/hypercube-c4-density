# Three crossing positions at distances (1,d,d+1)

These inputs refer to the minimum 15-switch, D=53, minimum-nine, 16+28 catalogue, using minimum seven-cube facet repairs with four lower and eight upper switches, and three crossing positions. The parity filter selects cases compatible with profile A. The physical refutations impose necessary conditions on a 683-edge square-free graph belonging to a fixed syndrome; their formulas need no additional axiom about the direction counts.

| d | upper sets at the fixed labelled shore | upper orbits | filtered distinct square syndromes | local CNFs with DRAT |
|---:|---:|---:|---:|---:|
|6|7,140|41|31|31|
|5|7,140|160|153|153|
|4|7,140|312|342|0|
|3|8,148|418|484|0|
|2|34,688|1,158|4,020|0|

The overlap ledger identifies six old-split rows among the 184 refuted formulas. The other 178 expand the prior comparison set. Among these five distance columns, 4,428 previously unrefuted distinct syndromes now remain open, with 331 at d=4, 470 at d=3 and 3,627 at d=2. These counts concern the supplied canonical ledgers.

For fixed distance the labelled representatives are the origin, its neighbour in bit zero and the point with bits 1 through d set. Translate the endpoint nearest to the isolated third point to zero, then permute the active coordinates. Every position triple with exactly one adjacent pair is covered; a three-vertex path with two adjacent pairs requires a different normalization. The seven-cube boundary of the triple has size 19. Write B for the eight upper edges, T for this boundary and H for their symmetric difference. For four lower edges U the crossing syndrome has size |U △ H| = 9. Counting intersections forces (|H|, |B ∩ T|, |U ∩ H|) to be (11,8,3) or (13,7,4).

The upper repair has degree at most three at every vertex, since toggling a full seven-edge star would otherwise give a shorter repair with the identical face syndrome. The enumerator far.py places the previously grown upper repairs relative to the three positions. The independent pass fixed.py chooses seven or eight of the 19 boundary edges directly, tries any needed eighth edge, tests degree and odd-face counts, and compares its entire labelled set with the images of the representatives under the fixed-shore stabilizer. It uses no upper seed list to produce its own candidates. When three of four lower edges lie in H, the fourth must share a square with one of the three: three edges touch six squares each, with at most three pairs sharing squares, so at least twelve faces have odd parity. A disjoint fourth would give at least eighteen, beyond sixteen. The remaining cases are tested explicitly in far.py.

Each orbit is classified by the full 53-face syndrome, including the minimum-nine test. In a fully odd source, summing the occupancies of all 64 squares on a fixed pair of axes gives even parity and counts every edge on either axis once. All eight directional counts therefore have the same parity. Profile A has seven odd counts, so the repair must have one or seven odd columns. Its vertical column contains three switches, leaving zero or six odd horizontal columns. [Earlier parity calculation](../../phase59/triads/README.md) · [Routes against prior classes](coverage.json). Summing columns can double-count isometric syndromes across different roots.

The row formulas implement the necessary square/degree inequalities and local parity clauses of the [physical decision model](../../phase59/decision/SCOPE.md). Each raw graph of the stated type provides an assignment by taking its actual edge bits, incident degrees and sums. The formula relaxes constraints outside this support; UNSAT therefore excludes a graph, whereas a SAT model would require a separate physical graph check. Direct reconstruction of the four-edge constraints uses the independent diagonal enumeration in phase59/triads/audit.py. The signed clauses encoding degree and union counts are inherited from the pinned model. The proof that an actual graph passes through all these local filters combines written counting arguments, geometric enumeration and machine-checked unsatisfiability. Formal receipt coverage is by individual formula.

Under Linux or WSL with Python 3 and GCC, run from this directory. The pinned version of Lean is 4.19.0. The argument after --lean is the actual executable. A single row can be replayed by replacing --all with its zero-based number.

```sh
for d in 6 5 4 3 2; do python3 -B far.py "$d"; python3 -B fixed.py "$d"; done
python3 -B cover.py
for d in 6 5; do python3 -B refute.py "$d"; done
python3 -B lrat.py 6 --all --lean /absolute/path/to/lean
python3 -B lrat.py 5 --all --lean /absolute/path/to/lean
```

For an inspectable standalone Lean source and the complete signed physical clauses, run `python3 -B lrat.py 6 0 --output /tmp/q8row` and enter the generated D6Row0000 directory. The two primary binary archives contain 27,964,310 bytes of compressed trimmed DRAT. Each derivation is converted to LRAT; the replay checks its compact core, checks every core clause at its given index in the complete CNF, and proves UNSAT for the complete input. The identifiers and both formula and reproducing trace hashes are saved per row. Reflection uses Lean.ofReduceBool in addition to standard Lean axioms. [Proof template](ProofRow.lean) · [Generator and verifier](lrat.py) · [d=6 discovery and DRAT receipt](d6-decision.json) · [d=5 discovery and DRAT receipt](d5-decision.json).

