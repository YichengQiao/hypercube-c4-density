# The 148 new A-compatible syndromes on an adjacent two-point shore

**Every one of the 148 formulas is unsatisfiable.** Independent C verification of all 148 DRAT proofs excludes a square-free graph with at least 683 edges in each indicated physical square-syndrome orbit, at arbitrary direction counts. Among the 714 adjacent-shore orbits new to the comparison, the other 566 fail the necessary parity condition for direction profile $(88,85,85,85,85,85,85,85)$. Together these two arguments exclude that profile on all 714 new orbits. These are native finite certificates with a paper graph-to-formula implication. The unrestricted 683-edge problem remains open.

The input is the 5,439-orbit, minimum-direction-nine, 53-even-square catalogue for the $16+28$ facet split, with four and nine horizontal repair edges and two vertical repair positions at distance one. Row indices here refer to this adjacent-shore catalogue. Its generation has a [separate geometric replay](../adjacent/replay.py). The verifier recomputes the physical square sets using diagonals of the cube, checks all 5,439 signatures are distinct up to signed-coordinate isometry, and reconstructs the following disjoint comparison. Rows admitting profile A by parity have exactly seven odd direction-pair families.

| First matching comparison category | Physical orbits | Pass A parity |
|---|---:|---:|
| Previously selected horizontal split | 1,728 | 252 |
| Earlier short catalogue | 138 | 33 |
| Earlier distant catalogue | 2,859 | 440 |
| New to the comparison | 714 | 148 |

The first three categories identify overlap. This batch makes no independent exclusion claim for those 4,725 rows. It tests the 148 rows in the last column of the last line. For each row choose raw physical edge bits, charge degrees at switch endpoints and possible empty-face corners, retain every switch role, and impose the required square parity wherever all four physical bits occur. This adds 256–309 odd faces per formula beyond those touching the support. The number of charged vertices ranges from 72 to 81. The [derivation](SCOPE.md) explains why every qualifying actual graph would extend to a model.

All jobs used one local process and a budget of 20,000 conflicts per formula. The four-row [pilot](pilot.json) used 2.691 CPU seconds and produced 1,101,436 compressed proof bytes. Across all 148 jobs the actual conflict counts were 2,647–11,504. Formula generation, proof discovery and compression consumed 108.960 CPU seconds, including the pilot. The [independent cold run](cold.json) consumed 59.638 CPU seconds and 60.770 wall seconds, with 88,344 KiB peak RSS. Including the outer source/ZIP verification and unpacking gives 59.792 CPU seconds and 61.905 wall seconds. The standalone archive contains 168,974,020 uncompressed DRAT bytes in 43,241,115 total archive bytes. No case timed out or remained unprocessed.

Download [the self-contained archive](certificates.zip), extract it in an empty directory, and run `python3 -B verify.py` on Linux or WSL with Python 3.10+ and GCC. The archive contains the input words, comparison catalogues, indexed manifest, formula generator, all 148 refutations, and the C checker and its original license. The archive SHA-256 is `9e32ce326af7866fd5609b6d61c56676be92b289ad0cfa4c14be39331e4c2b78`; the [manifest](manifest.json) SHA-256 is `fe59f582bd6fe8365d9329519514e59d540f6c17f4ddd743188a431849f37b42`. The [discovery receipt](discovery.json) and the frozen source ledger's SHA-256 distinguish this run from the previous distance-two catalogue.

From the project tree, run:

```sh
python3 -B replay.py --receipt my-cold.json
python3 -B control.py
```

The supplementary [physical control](control.json) is a genuine 537-edge graph on adjacent-shore row zero. Its counts of square occupancies zero through four are $(11,771,42,968,0)$. An independent diagonal enumeration verifies all 1,792 faces and the precise 53-face syndrome. The two degree inequalities evaluated on this fixed graph predict that the relaxation accepts target 633 and rejects 634. Both outcomes are reproduced on the actual gate extension. This check took 0.511 CPU seconds.
