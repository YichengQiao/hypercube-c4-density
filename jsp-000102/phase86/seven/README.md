# Seven crossings at 57 even squares

A square-free 683-edge graph on the eight-cube with 57 even squares and minimum directional incidence seven has distance at most 15 to the all-odd edge labellings. Incidence counts the even squares using a specified axis. This computational result applies to every direction profile and is silent on existence at distance 15.

## Coverage

Suppose the distance is at least 17. The [phase85 census](../../phase85/open17/README.md) has 243,292 isometry classes. Seven longer words match patterns already excluded by the radius calculation. The other 243,285 words have length 17. The uncompressed SHA-256 of the full seven-crossing stream is `13f205cc0b9dcceff9ad9da30b0028689c9c9004550f3ffef21bacb8cc3d957d`.

Take those shorter words in their original order, retaining their original zero-based indices. Each receipt records the configuration, ordered decisions and indices retained. A decision gives the integer score bound, width, number of additional factors, their initial charge, number of visited nodes, depth reached, feasible leaves and completion flag. Elimination requires zero feasible leaves, a positive completion flag and strictly fewer nodes than the cap. A missing plan or a cap hit retains the entire case.

| Wave | Width | Node cap | Input | Still open |
|---|---:|---:|---:|---:|
| Initial, next, finish | 19 | 42,000 | 243,285 | 29,527 |
| 1 | 21 | 160,000 | 29,527 | 2,973 |
| 2 | 22 | 800,000 | 2,973 | 661 |
| 3 | 24 | 1,600,000 | 661 | 38 |
| 4 | 24 | 24,000,000 | 38 | 10 |
| 5 | 23 | 24,000,000 | 10 | 8 |
| 6 | 24 | 120,000,000 | 8 | 0 |

The score bounds exclude 166,203 patterns without refinement. The successful plans visited 946,499,200 refinement nodes in total. This includes each pattern exactly once. The search distance is odd since toggling an edge reverses seven square parities. Hence excluding distance at least 17 gives the stated bound.

## Physical score and numerical method

All edge labellings with a given defect pattern are vertex switchings of the prefix all-odd labelling toggled on the representative word. To see this, integrate their difference along paths. Adjacent coordinate steps can be interchanged by square parity and identical successive steps cancel. Fixing one spin costs no generality. For a square-free graph write $Z,O$ for the counts of empty and opposite-pair squares, and $q(d)=(d-5)(d-6)/2$. The [degree identity](../../phase85/high17/README.md) requires

$$Z-O-\sum_x q(d_x)=3|E|-2048=1.$$

Variable elimination bounds this score from above, minimizing omitted degree charges over possible completions. Full squares incur a penalty of 58. A search with stronger conditional degree charges handles any remaining positive score. This terminal does not require a bound on the defect count or edit distance of other graphs.

The [phase85 worker](../../phase85/fast17/README.md) uses saturating byte sums and complement symmetry. Its abstract upper bound is `Clip85.upper`. Here [pairs.inc](pairs.inc) additionally computes pairwise maxima and saturated differences simultaneously. For a power-of-two stride $d<32$, one 32-byte block contains both partners. Output slot $k$ selects inputs numbered $a$ and $a+d$, where $a=2d\lfloor k/d\rfloor+(k\bmod d)$. For $d=16$ swap the two 128-bit lanes. For the shorter strides shuffle within each lane, retain eight maxima from each and concatenate them. At larger strides the corresponding contiguous blocks align directly. Partial blocks and elimination of the highest bit use the previous routine.

[Shuffle86.lean](Shuffle86.lean) checks the short-stride address maps, coverage of the input indices and the saturated subtraction identity in `Shuffle86.indices`, `Shuffle86.coverage` and `Shuffle86.difference`. Lean 4.19.0 prints only propext and Quot.sound for these statements. Native hardware semantics, their implementation, the physical census and evaluated decisions remain outside these theorems.

## Reproduction

Use Linux or WSL with Python 3.10+, GCC C++20, x86-64 BMI2, POPCNT and AVX2. Preserve the earlier source trees used by phase85. From this directory, a quick ledger check and an independent scalar sample need no large local input.

    python3 -B replay.py --summary
    python3 -B replay.py --sample
    lean Shuffle86.lean

To regenerate the full input in a new directory and replay successful decisions, use

    python3 -B ../../phase85/open17/census.py /tmp/open86
    python3 -B ../../phase85/open17/check.py /tmp/open86
    python3 -B replay.py --words /tmp/open86/7.gz

The last command checks the complete input hash, compares stored samples to their original words and rebuilds the worker in a temporary directory. Add `--all` to repeat every plan, `--kind quick` to bypass the new vectorized pairing, or `--kind scalar` to bypass vectorized gathers, the cached planner, the accelerated degree evaluation, half-sized penalty tables and byte saturation. The scalar and packed paths share the same scoring framework.

## Recorded checks

The nine native discovery receipts sum to 967.24 CPU seconds. The first two batches used the phase85 worker and the rest used the new vectorized routine. This sum excludes geometry, input loading, compilation, pilots, receipt compression and repeat checks. The [ledger](ledger.json) records each plaintext digest, configuration, counts and CPU time. The scalar cross-check confirmed all eight fields of 422 decisions, including every successful plan in the final three waves. It took 37.41 CPU seconds including compilation. A full scalar run was not performed.

The [cold full replay](cold.txt) rebuilt the fused worker in an empty temporary directory, read the original hash-locked seven-crossing input and reproduced all 243,285 successful decisions field for field. It took 622.64 process CPU seconds and 628.71 wall seconds, with peak resident memory 642,628 KiB. This repeat reused the generated geometry.
