# A 51-edge direction in the seven-cube

**The maximum is 299 edges** among square-free subgraphs of the seven-cube having exactly 51 edges in a prescribed direction. The other six directions have at most 248 edges in total. This second bound holds also with at least 51 prescribed-direction edges, by deletion. The upper bound is computer-assisted and uses the upstream classification described below. No restriction on square parity, regularity, other directional counts, or periods is imposed. It applies to an actual seven-facet of an eight-dimensional candidate but does not decide the eight-dimensional existence question.

The [299-edge table](q7-299.edges) deletes one designated edge from the [previous 300-edge table](../../phase68/next12/h12-300.edges). The seven counts are 40,42,42,40,42,42,51. Among all 672 squares the counts with zero through four selected edges are 0,108,6,558,0. [control.py](control.py) checks all endpoints, uniqueness, counts and squares and verifies a full satisfying assignment to a two-profile formula at 248. [Winner71.winner](Winner71.lean) checks this graph using the same physical predicate as the negative certificates.

## From arbitrary graphs to the catalogue

Place the prescribed direction last. A hole is an address in the six-cube with missing vertical edge. There are thirteen holes. If the upper bound fails, delete ordinary edges to leave exactly 249, keeping all holes fixed. An ordinary edge slot is a pair of corresponding edges in the two six-dimensional layers. A slot whose ends are both outside the holes allows at most one copy. Each ordinary direction therefore has at most 32+13 edges.

For each set of ordinary axes, all its parallel address faces partition the corresponding ordinary edges. The complete [local capacity table](../../phase63/transfer/caps.txt) for dimensions 1 to 4 gives upper bounds on these sums using the exact marked hole set in each face. In dimension 4 each table entry is at most 36+2 times the hole count (that is, 36+2t for t holes). Thus any four counts sum to at most 170. In dimension 5 the scalar horizontal bounds for 0 through 13 holes are

```
80 85 90 95 100 101 104 107 108 109 110 111 112 112
```

The maximum sum for two halves whose holes total 13 is 211. Every axis therefore has at least 38 edges. Sorting the six counts gives 45 possible spectra. Send an axis of minimum count to bit 5. Its count is at most 41 so the two halves must contribute at least 208 in the other directions. The smaller hole count must be 4, 5 or 6 by the displayed table.

| Minimum ordinary count | Sorted spectra | Rows after the parallel-face tests |
|---|---:|---:|
| 38 | 8 | 15,837 |
| 39 | 18 | 25,329 |
| 40 | 16 | 364,689 |
| 41 | 3 | 149,387 |

[scan.cpp](scan.cpp) enumerates every subset of the appropriate size on the smaller and larger halves. It places the smaller half in an isometry representative using adjacent coordinate swaps and a flip of bit 0. These generate all signed permutations. The larger half ranges over **all** its eligible labelled masks, with all distinct permutations of the five remaining directional counts. On a five-dimensional address face, each ordinary edge belongs to four of the ten four-faces, giving another cap by integer division of their summed capacities by four. If the prism over such a face has 7 to 9 holes, a total of 131 or 132 including vertical edges requires an eligible marked mask in the respective six-cube catalogue. The fast preliminary tests use the minimum requirement over possible spectra, and sums counting each ordinary edge ten times for four-axis sets and five times for five-axis sets.

[quota.cpp](quota.cpp) next splits the five ordinary counts on each of the six cuts into two integer vectors. Their subset sums must meet the caps of each half. For 7 or 8 holes at totals 131 and 132, the marked hole word and ordered five-vector must occur **together** in the catalogue. Each cut is tested separately. Failure on any cut is fatal. The 555,242 rows reduce to 62,791.

[prove.py](prove.py) sorts the quotas and reduces by their stabilizer and translations. It records and verifies the signed permutation back to every surviving row, giving 7,379 representatives. [groups.py](groups.py) then groups by the hole set alone. Its odd size fixes each coordinate sign by majority. Within that frame, use the multiset of Hamming weights of holes with positive coordinate as a coordinate sorting key. Try all permutations within ties. [multiple.py](multiple.py) verifies every recorded map and transports the quotas into the common frame. There are 1,055 hole words with 7,379 distinct word–quota pairs. For coverage only the verified maps are required.

## Terminal certificates

With a fixed word, the two horizontal graphs have 384 free physical edge bits. For each slot allowing both edges, count each omitted edge as one loss. In every other slot count one loss if both edges are missing. A busy slot of this latter kind is forbidden to contain both edges. In each direction the number selected plus the number of losses equals the number of available units. All horizontal squares are constrained as well. A selector is introduced for each quota vector, with at least one selector required. A forward unary threshold tree per direction bounds the losses for each selected profile. An unconditional bound uses the largest permissible loss among the profiles. Exact loss counts always give a valid extension of any physical solution. Conversely an accepted profile gives at least its quotas, and excess edges can be deleted.

All 1,055 disjunctions are UNSAT. The three bank files contain every full formula digest, DRAT digest and result. The original refutations were independently checked by C drat-trim. The five compressed core files each contain one JSON record per case with the chart index, one-based original clause IDs and the complete densely renumbered LRAT refutation. Clause contents, physical meanings and directional counting rules are regenerated and locked.

[ColumnGroup71.excludes](ColumnGroup71.lean) proves that a hypothetical square-free pair meeting any listed quota of a sheet satisfies every core clause on its assigned physical interpretation. In particular the only true selector can be the chosen one, and a threshold tag for an interval of a direction's loss list tests the difference of its two prefix counts. Each allowed rule is proved valid for this assignment. Core verification checks the interpretation of **every** included clause and uses Lean's LRAT checker. This needs no trusted correctness assumption for the DRAT-to-LRAT converter or for the original encoding. The universal physical bridge uses `propext`, `Classical.choice` and `Quot.sound`. The concrete verification theorem `Grouped71_0_1055.noPhysicalSheet` uses additionally `Lean.ofReduceBool` via `native_decide`. Its hypotheses include membership of the sheet and quota in the generated lists. `Winner71.winner` uses `propext`, `Lean.ofReduceBool`, `Quot.sound`.

The first two catalogue reductions, physical isometries and exhaustiveness of the supplied sheets are external to these Lean theorems. The inherited mathematical inputs include the unrestricted five- and six-cube ceilings of 56 and 132, the complete 131/132 six-cube atlas, the five-hole capacity of 101, and the small local tables. See [local table proof](../../phase63/localproof/README.md), [independent census](../../phase64/censuscheck/README.md), [five-hole inputs](../../phase68/cuts/inputs.json), and [Quarter69.upper with explicit hypotheses](../../phase69/quarter/Quarter69.lean). The replay uses these earlier inputs as supplied. It does not rerun their full construction.

## Reproduction

Use Python 3.10 or later, Linux or WSL, g++ with C++20 and x86 BMI2. Use Lean 4.19.0 commit 6caaee842e94. From this directory

```sh
python3 -B replay.py --lean "$LEAN"
```

This runs both geometry programmes from source, both isometry reductions, the independent graph check, all grouped LRAT and physical checks, and the positive Lean check. LEAN is the full path to lean or to lean.exe under WSL. With lean.exe a Windows python.exe is needed for the timing wrapper. No SAT solver or DRAT file is required. Plain `replay.py` checks geometry, positive graph and negative index only. To run or export the grouped terminal separately

```sh
python3 -B core.py 0 1055 --lean "$LEAN"
python3 -B winner.py --lean "$LEAN"
python3 -B core.py 0 1055 --export /new/empty/path
```

The export path must not exist. To build its modules independently from that directory, set LEAN_PATH to the directory and compile each name in modules.txt in order using `lean -j1 -o NAME.olean NAME.lean`. The export contains the upper-bound modules. Copy Winner71.lean and q7-299.edges there and compile Winner71.lean to add the matching positive example.

The optional `python3 -B replay.py --drat` checks original certificates using gcc and the earlier drat-trim source. Missing DRATs are regenerated on demand using python-sat 1.9.dev25 with cadical195, then rejected on any hash mismatch. To save these files for further use, run `python3 -B batch.py LO HI --restore` with the intervals (0,60), (60,300), (300,1055) for which the archives are absent. Existing files are kept. The archived cores plus the three small banks suffice for the Lean route.

## Measured resources

The recorded front end used 21.460 CPU seconds. The three successful discovery and C verification batches together used 111.527 CPU seconds. Their compressed original DRATs occupied 71,579,772 bytes. The five compressed LRAT/core files occupy 98,332,072 bytes. Their LRAT text alone expands to 342,269,753 bytes. A separate complete clean Lean run of the upper-bound terminal took 197.843 CPU seconds and 313.161 elapsed seconds, with a maximum individual Lean working set of 712,140 KiB. The positive Lean check took 6.628 CPU seconds and 7.668 elapsed seconds with a peak of 683,520 KiB. These timings exclude the earlier capacity computations, conversion of DRATs to LRAT, and exploratory runs. [Upper-bound build record](Grouped71_0_1055.json) · [Positive build record](winner.json) · [Release file checksums](release-files.json)
