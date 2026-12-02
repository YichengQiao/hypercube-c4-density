# Three crossing positions at distances 1, 3 and 4

**All 484 formulas are UNSAT.** Independent C verification and the Lean theorem for the full signed formula both succeeded for every row. This excludes 470 newly charged types and reproves 14 older ones. The five-column stage-61 ledger now has 3,627 previously untreated types, all in its distance-(1,2,3) column. The unrestricted 683-edge decision remains open. [Full result and archive digests](result.json)

The 22 proof archives total 63,090,804 bytes, with a largest archive of 3,466,484 bytes. Discovery, trimming and first C verification took 737.5180 CPU seconds. Separate C replay took 201.7702 CPU seconds. Regeneration and complete-formula Lean checking took 1,263.7179 CPU seconds, including 862.64062 CPU seconds inside Lean. The three stages total 2,203.0061 CPU seconds; no more than two rows ran concurrently. The highest observed process footprint was 650,036 KiB, and the largest per-row conflict count was 15,125. Software used was Python 3.12.3, GCC 13.3.0, python-sat 1.9.dev25 / Glucose 4 and Lean 4.19.0. The isolation test additionally reproduced the catalogue, the first three complete C/Lean refutations and standalone row-zero export from the 14 hashed inputs in the public checkout. [Isolation receipt](isolate.json)

The input consists of the 484 inequivalent square syndromes in the stage-61 `d=3` ledger. These are physical eight-cube syndromes with 53 even coordinate squares and a 15-edge minimum repair. Relative to the recorded cut, the repair has four lower, eight upper and three crossing edges. The crossing positions are 0, 1 and 14, with mutual Hamming distances 1, 3 and 4. The facets have 16 and 28 even squares. Nine even squares cross the chosen direction, which attains the minimum among the eight directions. The ledger was filtered by the necessary parity condition for axis profile $(88,85^7)$. The physical formulas used here allow arbitrary axis counts.

## Geometric coverage

`catalogue.py` builds the 1,024 physical edges and 1,792 squares, toggles the incident squares at each recorded repair edge and recomputes the individual 53-face syndromes. It checks their minimum cross count, all eight partitions, the direction-pair parity pattern, and the distinct canonical isometry keys. It also compares each new row directly with its representative in the frozen residual list. The 470 new entries have residual IDs 509 through 978 (inclusive). The 14 old entries have local IDs 49, 52–54, 57–59, 62–64, 67–69 and 71. Local and residual IDs begin at zero. The normalization and completeness of this input come from the earlier generation, its independent enumeration of the 8,148 labelled upper shores, and the cut-19 calculation. [Physical input audit](catalogue.json) · [Shore classification](../../phase61/shore/README.md)

For each fixed syndrome, the formula selects actual cube-edge variables. Every touched square has its prescribed target parity. Full target squares are forbidden, and disjoint squares whose four edge variables already occur are forced odd. For a target $G$ of at least 683 edges, a repair $T$, $U=G\cup T$ and $r=|T\setminus G|$, target empty squares must pay $1+Q(G)+O(G)$ and full union squares must pay $1+3r+Q(U)+O(U)$. Here $Q$ sums $(d-5)(d-6)/2$ over vertices, and $O$ counts squares consisting of two opposite edges. Restricting the nonnegative costs to the encoded local terms preserves these necessary constraints. Assigning the physical edge bits and evaluating each auxiliary predicate therefore takes any graph realizing the row to a satisfying assignment. [Model and counting proof](../../phase59/decision/SCOPE.md)

## Certificate chain

Glucose 4 produces a DRAT derivation for the full physical CNF. A C checker trims and checks the proof. A separate process regenerates each signed formula, reconstructs its four-edge clauses independently from cube diagonals and rechecks the archived DRAT. The Lean replay regenerates LRAT, checks the proof of the projected core and verifies the position of every core clause in the signed full formula. Its final theorem has the form `Shore63.D3RowXXXX.full_unsat`, with four decimal digits in the row ID. This stage uses Lean’s `native_decide`, which introduces `Lean.ofReduceBool`. The implication from a physical graph to this generated formula uses the stated counting argument and native geometry. The proof-checker controls include both a contradiction and an attempted refutation of a satisfiable input. [Lean template](../../phase61/shore/ProofRow.lean) · [Control receipt](control.json)

## Reproduction

Use the published project layout, Python 3.10 or later, GCC and Lean 4.19.0. The Linux or WSL verification commands below run from `jsp-000102/phase63/shore`. They use the archived compressed traces and require no SAT solver.

```sh
python3 -B replay.py --workers 2 --lean /absolute/path/to/lean
```

Each archive has at most 24 rows and is limited to fewer than 8,000,000 bytes. Archive 0 contains only the three pilot rows. For a single batch, run `python3 -B run.py check 0` and `python3 -B run.py lean 0 --lean /absolute/path/to/lean`. For an individual formula and inspectable proof:

```sh
python3 -B export_row.py 0 /tmp/q8-shore-d3-row0
cd /tmp/q8-shore-d3-row0
lean -j1 -DwarningAsError=true D3Row0000.lean
```

`parents.json` pins the 14 input files from earlier stages. The isolation test copies exactly these files from a checkout to a fresh temporary tree. Use `python3 -B isolate.py --parent-root /path/to/checkout --lean /absolute/path/to/lean`. Fresh discovery additionally requires `python-sat==1.9.dev25`. In a separate copy without shard outputs, run `batches.py --workers 2 --discover --lean /absolute/path/to/lean`. The program requests a budget of 30,000 Glucose conflicts per row. When invoking Windows Lean from WSL, make `python.exe` available on the WSL path. Otherwise the replay invokes the supplied Linux Lean directly.

