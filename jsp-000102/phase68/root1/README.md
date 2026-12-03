# Minimum partition slack one opposite the regular 302-edge root 1

For profile A, fix the labelled regular 302-edge facet called root 1 in the stage-64 catalogue. If the fourteen holes of the heavy direction on the opposite facet have proper affine span, a square-free 683-edge extension must have minimum partition slack at least two. This removes **all 291 remaining rooted orbits of minimum slack one, representing 578 labelled hole masks**. The previous stage had already removed all minimum-slack-zero cases. The new frontier contains **1,574 orbits and 3,130 labels**.

| Minimum slack | Remaining orbits | Remaining labels |
|---:|---:|---:|
| 2 | 1,348 | 2,686 |
| 3 | 209 | 413 |
| 4 | 17 | 31 |

The residual rows identify the root, orbit ID, fourteen-hole mask in hexadecimal, orbit weight and minimum slack. Their uncompressed SHA-256 is `858cce6626aed75ff8ca873829058c7d3ac87e90d2571f57c08d1ba58c9807fd`. Full-span masks are open at this root. This calculation concerns this one oriented root and profile A. [Exact masks](remaining.txt.gz) · [Tally](summary.json) · [Starting ledger](../../phase67/root1/SLACK4.md)

## Why the test covers physical completions

The six unknown light-direction totals of the far facet are 43,43,43,39,39,39. Exactly 85 joining edges must be selected. Choose any three light directions. The cube divides into eight cells. In each cell the fixed near half and the far heavy edges are known. Its forty free physical slots consist of 24 far light edges and 16 joins. The sum of occupied slots in this partition equals 85 plus the three chosen direction totals. If the sum of the eight local maxima exceeds this prescribed sum by one, exactly one cell has occupancy one below its maximum and the seven others attain their maxima.

The code lists all physically legal words at both levels of each such cell and groups them by their three directional counts. It then tests each possible position of the exceptional cell. A group survives only when it agrees with the current physical edge assignments and can attain the required directional totals in 13 integer projections. For each projection, replacing the other seven cells by their independent minimum and maximum covers every possible completion. Intersecting the forced bits and taking the union of the possible bits across surviving groups and exceptional positions gives valid physical implications. Shared slots use the actual graph edge numbers. The program checks that the three local blocks of eight slots have the same three physical directions throughout each partition.

The subsequent exhaustive branches use the stage-66 direction totals, physical no-square constraints, matching bound and branch rules. A case is counted as eliminated only when propagation rejects it or every child is eliminated. Reaching the depth or node cap keeps a case open for the next pass. Every physical extension of the fixed mask has assignments to the 384 far light edges and 128 joins examined by this program. [Two occupancy levels and propagation](one.inc) · [Physical search driver](run.py)

| Pass | Input orbits | Eliminated | Labels eliminated | Nodes visited | CPU seconds including compilation |
|---:|---:|---:|---:|---:|---:|
| 1 | 291 | 167 | 332 | 127,734 | 4.90 |
| 2 | 124 | 119 | 236 | 369,787 | 8.36 |
| 3 | 5 | 5 | 10 | 57,813 | 3.19 |

The five last orbit IDs were 64258, 69087, 78089, 104669 and 367966. The three-stage discovery used 16.45 CPU seconds; the two pilots used another 4.85. The peak measured child RSS in the main discovery was 296,920 KiB.

## Independent checks and replay

The primary cell enumerator splits a cell into two 20-slot halves. The independent enumerator fixes all 16 joins first and then enumerates the two 12-edge three-cubes, checking their mutual square constraints. On all 196 queried geometries the two implementations produce identical sorted physical word lists at both levels. These lists contain 48,756 maximum words and 1,626,527 words one below maximum. In each list the audit also directly embeds its first and last word into the five-cube and checks all 80 squares. The all-ones word supplies a negative control on every geometry. This audit used 3.19 CPU seconds. [Independent enumerator](catalog.inc) · [Per-geometry counts](audit.json)

Three orbit IDs, 55908, 67408 and 67974, also have independent C-verified DRAT certificates. Their physical CNFs use the older stage-67 optimal-word construction and its separate exceptional-cell flags. These three proofs do not use the new one-below-maximum enumeration or the thirteen projections. Proof discovery and verification used 3.89 CPU seconds and the three gzip files total 338,517 bytes. The full 291-case result uses replayable native enumeration. No new Lean proof of that result is claimed. [Per-formula hashes and proof sizes](sat.json)

From this directory, with the stage-64 through stage-67 dependencies, the project's `proof/q6_recheck/drat-trim.c`, Python 3, python-sat and GCC/G++ with C++20 support, run

~~~sh
python3 -B replay.py
~~~

This read-only command independently enumerates the local words, reruns the three complete search passes, recompiles the C checker, regenerates the three physical CNFs, checks their proofs and verifies the complete output ledger. A clean rerun used 21.51 measured CPU seconds across the five main computations and 35.70 wall seconds overall. Each C++ invocation runs single-threaded. The individual input and output lists, budgets and measured costs are in `pass1.json`, `pass2.json` and `pass3.json`.
