# Eight fixed-syndrome tests after the phase-57 release

The follow-up [349-row certificate](BATCH.md) closes the full A-compatible remainder of this finite ledger. The eight cases below establish which local strengthening suffices and are counted once in that larger result.

This pilot treats the first eight locally satisfiable rows in the frozen [phase-57 manifest](../../phase57/extension/full-manifest.json). Their zero-based indices are $8,13,22,24,26,28,29,30$. A complete SAT assignment survives the first refinement for all eight. A stronger, all-role refinement produces independently verified DRAT refutations for all eight. These are stage-58 native results. The stage-57 counts, archive and Lean theorems retain their original scopes.

| Row | New odd faces on existing variables | Violations by the old model | Charged vertices in spin model | Conflicts for refutation |
|---:|---:|---:|---:|---:|
| 8 | 4 | 0 | 75 | 4,491 |
| 13 | 4 | 0 | 79 | 7,632 |
| 22 | 8 | 0 | 73 | 7,233 |
| 24 | 14 | 4 | 73 | 6,252 |
| 26 | 10 | 0 | 75 | 8,310 |
| 28 | 13 | 3 | 74 | 6,750 |
| 29 | 8 | 0 | 76 | 6,218 |
| 30 | 10 | 0 | 75 | 7,924 |

For each raw formula, inspect the original clauses to find the physical edge variables that actually occur. Every coordinate square disjoint from the repair $T$ must have odd occupancy. If its four edge variables already occur, add the eight clauses forbidding the eight even configurations. Rows 24 and 28 require a new satisfying assignment. Every recorded model is checked against all original and added clauses, including its auxiliary values.

The second formula uses one Boolean spin $s(x)$ per cube vertex. On the edge from $x$ along axis $i$, with $x_i=0$, the reference occupation is $1+\sum_{j<i}x_j$ modulo two. Each square has odd reference occupancy: for directions $i<j$, flipping $i$ changes the $j$-edge occupation and flipping $j$ preserves the $i$-edge occupation. The target edge bit is the reference occupation plus $s(x)+s(x\oplus e_i)$ and the indicator of the switch edge, again modulo two. Every graph with the specified square syndrome has this representation. Indeed, the difference of its switched edge set and the reference has even parity on every square. Summing that difference along a path from the origin defines $s(x)$ independently of the path: swapping two successive distinct directions uses a square and backtracking cancels a pair. Taking $s(0)=0$ fixes the redundant overall spin flip.

Use the two physical degree-charge inequalities from the [phase-57 argument](../../phase57/extension/METHOD.md). In each inequality retain charges at switch endpoints and at all corners of the 53 candidate empty squares. Every degree summand is nonnegative, so the enlarged set still gives necessary inequalities for any genuine target. This comparison changes both the edge parametrization and the set of charged vertices. The paired tests below isolate the change that suffices on these eight rows. Each UNSAT certificate excludes a square-free graph with at least 683 edges in its listed physical syndrome and its relabelings. The remaining stage-57 locally satisfiable rows were outside this pilot.

## Replay

### Separating the two changes

All eight samples have the same outcome in the following two-by-two comparison. Here “raw” uses the original touched-face parity clauses; it does not include the optional extra closed-face clauses in the first table.

| Edge representation | Charges at switch endpoints | Charges also at the possible empty-face corners |
|---|---:|---:|
| Raw edge bits | 8 SAT (stage 57) | **8 UNSAT** |
| Vertex spins on the whole cube | 8 SAT | **8 UNSAT** |

Thus enlarging the charged vertex set suffices on each of the eight physical supports, even with the original raw representation. Enforcing the complete cube syndrome by spins alone leaves eight satisfying assignments. Each assignment reconstructs an actual square-free cube graph with its prescribed syndrome. In row order their edge counts are 543, 507, 539, 523, 549, 529, 527 and 537. For each graph the [paired-test manifest](ablation-cases.json) includes its complete edge list and the five counts of square occupancies. These graphs satisfy the endpoint relaxation at its target setting while falling short of 683 edges.

For the paired tests run `python3 -B ablation.py --receipt my-paired.json`. With the same 20,000-conflict budget per formula, the sixteen discoveries and their first checks took 8.297 CPU seconds and 10.290 wall seconds. The separate cold run took 3.489 CPU seconds, 4.296 wall seconds and 68,512 KiB peak memory. The eight raw/corner DRAT traces have 7,619,616 uncompressed bytes and 1,801,332 compressed bytes. They are second refutations of the same eight signatures. [Paired discovery](ablation-discovery.json) · [Paired cold replay](ablation-cold.json)

### Original two variants

Run `python3 -B check.py --receipt my-cold.json` on Linux or WSL with Python and GCC. It regenerates sixteen CNFs, checks all eight saved raw models clause by clause, and compiles and invokes the independent C checker on eight proofs. Discovery used Glucose4 and 20,000 requested conflicts per formula. It took 9.607 CPU seconds and 11.396 wall seconds including a first certificate check. A second run used 3.361 CPU seconds, 4.816 wall seconds and 75,288 KiB peak memory. The proofs occupy 2,151,940 compressed bytes (8,557,345 original). [Per-formula hashes and solver records](cases.json) · [Discovery receipt](discovery.json) · [Cold receipt](cold.json)
