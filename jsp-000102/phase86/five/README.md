# Five crossings at 57 defects

**Theorem.** Let $G$ be any square-free subgraph of the eight-cube. Suppose exactly 57 coordinate squares have even occupancy and the smallest number of such squares using any one direction is five. If the minimum distance to an edge labeling that is odd on every square is at least seventeen, then $|E(G)|\le681$.

The proof uses an exhaustive native calculation. It places no restrictions on direction counts or vertex degrees. It needs no prior edge upper bound, distance or defect floor on other graphs, or lower bound on the number of edges meeting all empty squares. More precisely, **every** square-free realization of any of the 247,496 listed defect sets has at most 681 edges. This assertion includes defect sets that might admit shorter repairs than their listed representatives.

## Geometry input

Use the [phase 85 inverse-placement census](../../phase85/open17/README.md) at threshold seventeen on a minimizing axis. The two seven-cube layers have shortest repair words $A,B$. A vertical shore $S$ adjusts the opposite word to $H=B\triangle\partial S$. The five crossing defects project to $A\triangle H$. Since $(A,H)$ gives another repair, the necessary overlap is $(|A|+|H|-5)/2\ge6$. The three-anchor search covers every placement with this much overlap. The necessary rows and shore sizes use the recursive copying bounds and edge-isoperimetric inequality, as in the [radius argument](../../phase85/radius/README.md). Explicit shorter cuts can discard a placement. Exact coordinate symmetries suffice for merging identical patterns. The geometry and class coverage use these earlier native and mathematical arguments.

There are 85 arithmetic rows. The input stream has 53,145,292 bytes after decompression and is authenticated against [5.json](../../phase85/open17/5.json). Its zero-based indices $0,\ldots,246923$ have seventeen toggles. The last 572 entries have nineteen toggles. The separate check in long.py compares those 572 words **literally** with the corresponding radius words and recomputes their successful scalar prices. All 572 agree. No isometry lookup is needed for that comparison.

## Exclusion by spin prices

Let $e=|E(G)|$, $Z$ count empty squares, $O$ count squares with exactly two selected opposite edges and $q(d)=(d-5)(d-6)/2$. Every incident pair of selected edges occurs in exactly one square. In an unfilled square of occupancy $k$, the number of such pairs is $k-1$ plus one for an empty square and minus one for an opposite pair. Thus

$$\sum_x\binom{d_x}{2}=7e-1792+Z-O,\qquad
Z-O-\sum_x q(d_x)=3e-2048.$$

The required score for $e\ge683$ is at least one.

For each defect set, start with the all-odd prefix labeling and toggle the recorded edges. Every other realization differs by XOR of endpoint spins. Indeed, the difference has even parity on every square. Summing it along a path gives an endpoint potential independent of the path, since step transpositions and removal of double steps suffice to reduce any path to the standard one. Thus the finite price covers arbitrary choices of all remaining physical edges.

The [phase 85 integer calculation](../../phase85/fast17/README.md) puts reward one on an empty square, minus one on an opposite pair, minus 58 on a full square and zero otherwise. It charges only lower bounds on $q$ from the known spokes, first by eliminating spins in buckets and then by refining the local charges conditionally. A dropped nonnegative charge can only increase the score. Clipping a negative sum upwards or capping a branch loss at 127 is also conservative. Positive overflow is impossible since there are only 57 positive unit rewards. An exclusion requires no feasible leaf and strictly fewer visited nodes than the specified limit.

Each successful search bounds the physical score by zero. The wedge identity then gives $3e\le2048$, hence $e\le682$. Counting square occupancies modulo two gives $7e\equiv1792-57\equiv1\pmod2$. Thus $e$ is odd and $e\le681$, proving the theorem. We do not assert that equality is attainable. The Lean result [Clip85.upper](../../phase85/fast17/Clip85.lean) addresses abstract clipping arithmetic. The physical enumeration, native instruction implementations and all per-class decisions are outside that theorem.

## Accounting

| Input | Checked | Retained |
|---|---:|---:|
| Initial checkpoint | 80,000 | 8,432 |
| Rest of the first pass | 166,924 | 9,424 |
| Merged retry | 17,856 | 1,259 |
| Second retry | 1,259 | 40 |
| Third retry | 40 | 8 |
| Fourth retry | 8 | 4 |
| Fifth retry | 4 | 3 |
| Sixth retry | 3 | 2 |
| Final retry | 2 | 0 |

The exact priority settings, ordered index checks and plaintext ledger digests are in certified.json. First-pass failures and all attempted configurations are preserved. The verifier checks that the successful indices, each counted exactly once, are the complete range of seventeen-edit rows. The first 120,000 cases used the earlier byte worker. At a completed block boundary we switched to the [fused implementation](../seven/fuse.py), which computes signed maxima and saturated differences in groups of 32.

## Reproduction

Use Python 3.10+ and GCC C++20 on Linux or WSL, with AVX2, BMI2 and POPCNT. Keep the earlier census, price-worker sources and their dependencies. Run in this folder. The census directory must initially be absent.

```sh
python3 -B ../../phase85/open17/census.py /tmp/open5
python3 -B ../../phase85/open17/check.py /tmp/open5
python3 -B verify.py /tmp/open5 --fused
python3 -B long.py /tmp/open5
python3 -B verify.py /tmp/open5 --sample
```

With a verified census, omit the first two commands. The third recompiles in temporary storage and checks all successful seventeen-edit decisions. Omitting --fused selects the earlier byte implementation. The --all option includes every unsuccessful configuration. The --sample option uses uncompressed scalar tables on regularly spaced records from every large block and all 40 final successful decisions. The --scalar option extends that comparison to every successful decision. The --ledger option only audits the saved records. The [initial checkpoint](FIRST.md) has a separate driver for its 80,000 cases.

The price runs use an existing authenticated census. The initial run times are in run.txt and stage0.txt through stage7.txt. The fresh successful-decision verification, 712 scalar comparisons and all 572 longer cases are recorded in cold.txt, control.txt and long.txt respectively. The scalar comparisons took 22.951 CPU seconds and the longer cases took 7.237. We did not repeat the seventeen-edit calculation entirely with scalar tables or regenerate the geometric input in this directory.
