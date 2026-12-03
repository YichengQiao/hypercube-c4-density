# Independent physical orbit census

[audit.py](audit.py) uses the separate [isometry and multiplicity checker](../../phase72/mixed/audit.cpp), with **no spectrum filter**. It independently compares the decompressed hashes, rooted and labelled populations and per-spectrum orbit counts with all three records of the [generator](generate.py). For each earlier restricted spectrum, even an empty one, it recovers the same population as [before](../../phase72/mixed/audit.json).

| Minimum direction | Rooted words | Isometry classes | Labelled graphs |
|---:|---:|---:|---:|
| [18](audit18.json) | 121,881 | 13,846 | 614,330,880 |
| [19](audit19.json) | 243,857 | 202,362 | 9,304,619,520 |
| [20](audit20.json) | 2,795,461 | 713,400 | 32,731,750,656 |
| Total | 3,161,199 | 929,608 | 42,650,701,056 |

For a square-free six-cube with 130 edges, the minimum count lies in 18 through 21 by the five-cube maximum 56 and averaging. The three cases here require the unordered five-cube sizes $56+56$, $55+56$, and $54+56$ or $55+55$, respectively. The [previous coverage proof](../../phase72/mixed/AUDIT.md) applies with its spectrum restriction omitted. A minimum of 21 is outside this audit.

The independent labelling checker verifies physical edges and square-freeness of every packed representative. It counts stabilizers, checks all orbit sizes against them, computes the number of normalized presentations using every eligible minimum cut, and checks the number against the observed distinct rooted words. It tests the side normalization, identifies and counts each input word by independent isometry comparisons and requires exact agreement on each orbit. Hash ties in the invariant are resolved by retaining all tied labellings and comparing full physical graphs. This audit checks every emitted graph, duplicates and masses. It cannot detect an entirely missing orbit on its own. Completeness still uses the upstream rooted search, including the dense five-cube atlas and exhaustive generation of crossing sets. This procedure is outside Lean.

From this directory, with Python 3 and G++ on Linux, put the generator outputs in a fresh directory and run

~~~sh
for k in 18 19 20; do
    python3 -B generate.py "$k" --output "$dir"
done
python3 -B audit.py --inputs "$dir"
~~~

The three audit computations took 0.30, 1.38 and 10.83 CPU seconds. Including two independent compilations the measurement was 18.23 CPU seconds. This excludes the generator.
