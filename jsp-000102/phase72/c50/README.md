# A prescribed 50-edge direction in the seven-cube

A square-free seven-cube with 50 edges in a prescribed direction has **at most 302 edges, and 302 is attained**. No other hypotheses on the graph are needed. The proof uses the external local bounds and native census below. The 252-edge bound on the other directions also holds if the prescribed direction has at least 50 edges, by deletion. This alone does not settle the eight-cube question.

## Upper bound

Use the [same projection onto six address coordinates](../../phase71/column/README.md) with **14** holes in the prescribed column. A counterexample can be trimmed to 253 ordinary edges. Each ordinary column has at most 46 edges by counting the 32 slots plus at most 14 duplicates incident to holes. Any four columns sum to at most 172 by summing the local four-address capacity bound of 36+2t for t holes. The [five-address bounds](../../phase69/quarter/Quarter69.lean) for 0 through 14 holes are

```
80 85 90 95 100 101 104 107 108 109 110 111 112 112 112
```

For a split into k and 14−k holes, k from 0 to 7, the upper bounds on the other five columns therefore sum to

```
192 197 202 206 210 210 212 214
```

Every ordinary column has at least 39 edges. Choose a minimum ordinary axis, so it has at most 42 edges and the other five sum to at least 211. Only on this chosen axis do we require a 6+8 or 7+7 split. If both sides have seven holes, at least one of their individual capacity bounds is at least half the required five-axis total. Choose that side first by flipping the cutting coordinate if necessary. All further coordinate permutations and flips apply to both halves together. This allows the first half to be in canonical position while the second runs through all labelled placements and the other five quotas through all distinct orders.

The [parallel-face scan](scan.cpp) is adapted from phase 71. It applies all oriented subset capacities as there, including the necessary marked 131- and 132-edge prism tests. It allows arbitrary hole counts on cuts other than the chosen one. The native input classifications, arithmetic filters, and isometry reductions are outside the Lean proofs.

| Minimum column | Sorted spectra | Half placements tested | Rows surviving |
|---|---:|---:|---:|
| 39 | 5 | 1,600 | 0 |
| 40 | 14 | 1,600 | 0 |
| 41 | 11 | 513,288 | 25 |
| 42 | 1 | 2,196,888 | 0 |

There are three ways to check the last 25 rows.

* [quota.cpp](quota.cpp) requires the two five-vectors on each cut to meet their individual subset capacities and add up to the prescribed column counts. Marked masks and spectra are checked jointly on 7- and 8-hole prisms of 131 or 132 edges.
* [audit.py](audit.py) assembles subset capacities directly from point lists and iterates the total of one half first. For 22 rows it needs only unmarked spectra for high prisms. The remaining rows 4, 9 and 10 (zero-based) fail at cuts 3, 2 and 4 respectively with marked spectrum membership. Both checks share the [local tables](../../phase63/localproof/README.md) and the [high prism catalogue](../../phase64/censuscheck/README.md).
* [lean.py](lean.py) independently sends the actual 25 masks and quotas to three physical sheets by signed permutations. The [packet](cores.json.gz) stores the maps, of multiplicities 7, 3 and 15, and three LRAT proofs with original clause indices. This method omits both preceding quota-splitting tests. The generated theorem `C50.noPhysicalSheet` excludes every square-free pair of layers meeting any quota on the supplied sheets, by [the physical clause interpretation](../../phase71/column/ColumnGroup71.lean). It depends on `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. The catalogue coverage and isometries are checked outside Lean.

## Construction

The [edge list](q7.edges) comes from a signed-vertex search in the family with an odd number of edges in every square. The upper-bound search is unrestricted. The directional counts are 42,40,44,42,42,42,50. Exactly 102 squares have one edge and 570 have three. [find.py](find.py) checks the endpoint ranges, single-bit differences, uniqueness, all pairs of vertices for common neighbours and all 672 coordinate squares. [Winner72.winner](Winner72.lean) verifies the table with the same geometric predicate used in the upper bound. Its axioms are `propext`, `Lean.ofReduceBool` and `Quot.sound`.

## Reproduction

From this directory with Linux or WSL, Python 3.10 or later, C++20, BMI2 and Lean 4.19.0

```sh
python3 -B find.py
python3 -B scan.py 253
python3 -B quota.py 253
python3 -B audit.py
python3 -B lean.py --lean "$LEAN"
```

For a standalone source tree use `python3 -B lean.py --export /new/path` and compile the modules there in modules.txt order with LEAN_PATH set to that directory. The default replay does not solve new SAT instances or require the large phase 71 proof banks. Optional `lean.py --find` recreates and checks all three DRATs using python-sat 1.9.dev25, gcc, the earlier project drat-trim source and phase61/shore/compact.py. Optional `find.py --find` repeats the deterministic 1,000-restart search with 4,000 iterations per restart and seed 680193. It uses phase68/construction/gauges.cpp.

The physical construction used 0.996 CPU seconds. The scan used 2.326 CPU seconds and the first quota test 1.120 CPU seconds. The alternate quota check took 0.25 elapsed seconds. Discovery, C checking, LRAT conversion and a clean six-module Lean build together used 18.624 CPU seconds and 21.515 elapsed seconds, with peak Lean working set 679,428 KiB. The compressed three-sheet packet is 168,420 bytes. These timings exclude upstream work and preliminary trials. [Build record](lean.json) · [Witness record](witness.json)
