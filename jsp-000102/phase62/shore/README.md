# The three-switch shore at distances (1,4,5)

This directory addresses the stage-61 `d=4` ledger. The eight-cube target has 683 edges and no coordinate square, while its chosen minimum repair has 15 switches and 53 even squares. In the represented orientation, four switches lie on the lower seven-facet, eight on the upper one, and three are crossing edges. The crossing positions have pairwise distances 1, 4 and 5; their normalized representatives are 0, 1 and 30. There are 16 and 28 even squares on the two facets, nine crossing even squares, and every direction crosses at least nine. The ledger has already applied the necessary direction-parity condition for profile $(88,85^7)$.

## Indexing and evidence

**All 342 archived formulas are UNSAT.** The independent C replay and the Lean theorem for each full formula both passed. This removes the 331 new types in the (1,4,5) branch and independently reproves the other eleven rows. The five-column stage-61 ledger has 4,097 previously untreated classes left after this result, with 470 at distances (1,3,4) and 3,627 at (1,2,3). This count refers only to that ledger.

The 16 ZIP files total 48,040,826 bytes. The largest is 3,672,224 bytes. Discovery, proof trimming and the first C verification took 573.1948 CPU seconds. The separate full C replay took 151.5933 CPU seconds. Regenerating the formulas, exporting LRAT, projecting and checking full unsatisfiability in Lean took a further 935.4656 CPU seconds, including 621.03125 in the Windows Lean processes. Total metered work across the three stages was 1,660.2537 CPU seconds with at most two workers. The highest individual process measurement was 681,460 KiB. The largest conflict count was 15,477. Each formula and refutation has a digest in the per-shard manifests. [Combined receipt](result.json)

`catalogue.py` independently reconstructs all 1,792 squares from their physical endpoints. It reconstructs each row's entire 53-square syndrome, checks all eight directional partitions and their minimum, checks the seven odd direction-pair planes and verifies distinctness using the public cube-isometry key. The input contains 342 rows, of which 331 represent new classes numbered 178 through 508 in the previous residual ledger. Eleven rows had another cut previously covered: 41–43, 46–48, 51–53, 55 and 57. The manifest `catalogue.json` records the explicit complement. The shore normalization and completeness of the input follow from the stage-61 shore generation, its independent upper placement check and the cut calculation in `Shore19.lean`.

For each row, the inherited physical generator forms a necessary CNF for a square-free target of the specified syndrome and density. It uses physical bits on the relevant edges, the full list of touched squares, parity on disjoint squares whose four edge variables occur, and lower bounds on target and union degree costs. A graph that realizes the row extends to a model by assigning its actual edge bits, degree indicators and threshold auxiliaries. This is the stage-59 physical counting argument. The direction profile selects input syndromes; the row formula itself permits all direction counts. The generated formula is a relaxation of the all-Q8 existence question. Its unsatisfiability rules out its complete row orbit.

Glucose 4 produced the raw DRAT. The C verifier first checked and trimmed it. A separate run regenerated the full formula, reconstructed the local four-edge constraints from cube diagonals, and checked the archived trimmed DRAT. Another process then regenerated the LRAT from that archive. For each row, Lean checks the LRAT core, verifies that its clauses are exactly the indicated entries of the full CNF, and proves `Shore62.D4RowXXXX.full_unsat` for that full list. The proof uses `Lean.ofReduceBool` for native evaluation alongside the standard Lean axioms. The claimed graph-to-CNF implication also uses the prior mathematical model and the native geometric generation. The per-row Lean theorem is the statement about the whole signed clause list. A negative checker control rejects an attempted refutation of the satisfiable one-clause formula $(x)$.

The upstream [shore generation and fixed-placement audit](../../phase61/shore/README.md) establish the catalogue scope. The [fixed-syndrome model](../../phase59/decision/SCOPE.md) states the two physical charge inequalities used in each row.

## Reproduction

Use the published tree layout, Python 3.10+, GCC and Lean 4.19.0. From `jsp-000102/phase62/shore` on Linux or WSL:

```sh
python3 -B parents.py
python3 -B catalogue.py
python3 -B control.py
python3 -B batches.py --workers 2 --lean /absolute/path/to/lean
python3 -B summary.py
```

A single batch can instead be replayed with `python3 -B run.py check 0` and `python3 -B run.py lean 0 --lean /absolute/path/to/lean`. Shard numbering begins at zero. Shard 0 contains the three pilot rows. Further shards contain no more than 24 rows each. On WSL with a Windows `lean.exe`, `python.exe` must be present on the WSL executable path; the small `winlean.py` helper stages transient files locally and meters the child Lean process. Native Linux Lean needs no Windows helper. Discovery additionally used `python-sat==1.9.dev25` and a requested budget of 30,000 conflicts per row. Ordinary proof replay requires no SAT solver. For a fresh discovery, work in a separate copy with the shard output files removed, and use `batches.py --discover`; existing completed shard outputs are retained.

To inspect one labeled formula, its independently checkable DRAT and LRAT, its projected clause IDs and the generated Lean source:

```sh
python3 -B export_row.py 0 /tmp/q8-shore-d4-row0
cd /tmp/q8-shore-d4-row0
lean -j1 -DwarningAsError=true D4Row0000.lean
```

The additional isolation check copied exactly the 14 pinned dependencies from the public checkout into an empty temporary project. It reproduced the 342-row catalogue audit, C and Lean checks for the first three rows, and the standalone row-zero export. To repeat it against a public checkout, use `python3 -B isolate.py --parent-root /path/to/public-checkout --lean /absolute/path/to/lean`. [Isolation receipt](isolate.json)

`parents.json` hashes the frozen generator, geometry, ledger and C checker used here. `part-*-lean.json` records the full DIMACS and LRAT SHA-256 digests per row. Each `part-*.zip` holds compressed trimmed traces; each `part-*.json` records the matching formula, proof, counters and archive checksum. `summary.py` reconciles all IDs, digests, stages and sizes. Its `--partial` option reads a running campaign without asserting completion. The two facet sizes, shore type, selected profile and repair branch are part of the scope; the unrestricted decision whether 683 edges exist remains open.

