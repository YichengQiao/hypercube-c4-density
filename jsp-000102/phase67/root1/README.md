# All zero-slack boards at root 1

Every zero-slack proper-affine-span candidate remaining at the oriented 302-edge root 1 is impossible: **141 physical isometry classes, covering 279 labelled root/hole-mask pairs**. The incoming ledger contains 2,007 classes with 3,988 labels. After these refutations the proper-span frontier consists of 1,866 classes with 3,709 labels, all at root 1. The other 19 roots were closed for proper spans in phases 65–66. This leaves the full-span masks at every root and the general eight-cube problem open. [Incoming ledger](../../phase66/single/front.json) · [Exact reconciliation](summary.json) · [Remaining physical masks](remaining.txt.gz)

A root specifies the near 302-edge seven-dimensional facet. In an A-profile 683-edge extension, the opposite facet would have 296 edges. Fourteen holes fix its heavy direction, and its remaining six directions must have 43,43,43,39,39,39 edges. There must be exactly 85 joins. For a triple of light axes plus the heavy axis there are eight disjoint four-cubes. In each cell the 24 unknown far light edges and 16 joins give a 40-slot physical word. The near graph and the eight possible heavy-hole positions give an exact local capacity c. The eight capacities minus the required aggregate (85 plus the three prescribed light counts) give that partition's slack. The ledger records the minimum over all twenty partitions.

## Complete formulas with optimal-word constraints

The first 512 variables are the 384 free far light slots and all 128 joins. The model retains the full physical square prohibition after substitution of the near edges and heavy holes, and exact cardinalities of the seven remaining direction counts. For each partition with slack at most the chosen threshold, every cell has a Boolean defect flag. A nonoptimal physical cell costs at least one unit; flags may take precisely these actual nonoptimal values. Thus at most the partition's slack many flags need be true. If a flag is false the 40 slots must equal an optimal physical word. There is no assumption about any period of the far graph. [Formula generator](diagram.py) · [Inherited physical cell maxima](../../phase64/censuscheck/conditional.cpp)

All optimal words for a queried near graph and hole mask are enumerated by splitting the cell at the heavy coordinate into two 20-bit systems. Words in the first half are enumerated explicitly. A downward-closure table on available second-half variables gives the possible optimal cardinality after crossing-square conflicts are removed. All partners attaining the given capacity are enumerated. This is the phase 64 physical enumerator, reused at the full set of queried keys.

To express even large optimal-word families, the new CNF extracts their common bits, builds a binary decision diagram in ascending physical bit order for the remaining bits, drops equal children and shares repeated nodes within the cell. The root is required if the defect flag is false. From an active node the value of the tested physical edge forces the corresponding child; a rejecting child forbids activation with that edge value. For an accepting word one can activate exactly its path, and when the flag is true all nodes can be left inactive. Conversely an active root on a rejecting word requires a rejecting branch. Thus every real completion extends to the CNF. The independent audit evaluates every member word and counts the diagram's entire accepting language by summing both child counts with the number of skipped bits. The counts coincide. It also reconstructs all 80 physical squares of the five-cube local geometry, checks that each optimum attains the indicated capacity with zero four-cycles, and rejects a strict subword at each of the **214 tables**. All **44,555 optimal physical words** were checked. [Truth and geometry audit](audit.py) · [Receipt](diagram-audit.json)

| Original minimum slack | Open orbits after this batch | Open labelled masks |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 291 | 578 |
| 2 | 1,348 | 2,686 |
| 3 | 209 | 413 |
| 4 | 18 | 32 |

CaDiCaL 1.9.5 with a requested 12,000 conflicts per row proved 140 cases for a diagram threshold of two. Row 515240 stopped UNKNOWN at this setting. Raising the diagram threshold to four proved its complete formula in 5,604 conflicts, against a requested budget of 40,000. The solver budgets and actual conflicts for every trial are stored separately. All 141 proofs were trimmed and checked again against the original complete signed formulas using the independent C verifier. The four proof archives contain 8,194,613 bytes of gzip members before ZIP headers. The discovery and C proof checks together used 83.124 CPU seconds, excluding the preliminary experiments. The input and output lists retain the original zero-based orbit numbers and orbit weights. SHA-256 of the uncompressed residual file is `794c367f139bac0748a6a1d11d20166ce027a408c8c564852f61f2ccab7c991f`. [Witness hashes and archives](summary.json) · [Batch proof replay](proof.py)

## Lean and replay

The hardest row in the initial run also has a Lean LRAT audit. The rebuilt formula has 42,342 variables, 119,442 clauses and SHA-256 `e265929d085ab1b5a0c534fa333f350ce5469ee7304c5a94733d2839cc49e08d`. The theorem `Affine67.Board515240.full_unsat` covers the entire signed CNF using Lean 4.19's certified LRAT checker and `Lean.ofReduceBool`. Its C/LRAT/Lean replay used 3.687 CPU seconds, peaking at 625,604 KiB. The remaining 140 formulas have C-checked DRAT. The graph-to-formula argument and the antecedent facet enumeration have separate physical checks. [Lean statement](Board515240.lean) · [Signed-formula receipt](lean.json)

In this directory with the restored phase 66 public parent, GCC/G++ with C++20, the pinned PySAT build, and Lean 4.19.0, run

~~~sh
python3 -B replay.py --lean /absolute/path/to/lean
~~~

The default run builds the charts, compares every complete formula hash, checks every archived DRAT in C, verifies the geometric word tables and reconciles the original and final frontiers. Omit `--lean` for the native/C run. Use `--short` for the word, coverage and archive-integrity checks, with the single full Lean/C replay still available via `--lean`. Sources and required receipts are listed in `release.txt`. The remaining masks have no certified extension or refutation here.
