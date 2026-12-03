# Horizontal capacity at every fixed six-cube column size

Let \(C(k)\) be the largest number of edges in the other five directions of a square-free six-cube with exactly \(32-k\) selected edges in one designated direction. The missing positions are free to vary over all \(k\)-subsets. For all \(0\le k\le32\),

\[
C(k)=
\begin{cases}
80+5k & 0\le k\le4,\\
101 & k=5,\\
104 & k=6,\\
100+k & 7\le k\le12,\\
112 & 13\le k\le32.
\end{cases}
\]

This scalar capacity permits a different placement of the missing positions at each optimum. A specific mask or a specified ordinary direction profile can have a smaller maximum. The maximum total edge count at a fixed column size is \(C(k)+32-k\).

## Upper bound

For a fixed ordinary axis, each of the 16 slots in the address five-cube can be occupied in both layers only if one of the two vertical positions at its ends is missing. These slots are a perfect matching on the 32 addresses. Their total occupancy is therefore at most \(16+k\). Summing gives \(80+5k\).

The maximum of 56 in each five-cube layer caps the horizontal total at 112. The six-cube ceiling of 132 caps it at \(100+k\). When \(k=6\), the vertical count is 26. Each six-cube with 131 or 132 edges has at most 25 edges along any direction, so the total is at most 130 and the horizontal count is at most 104. At \(k=5\), the prior check of all 201,376 masks reduced the 102-edge threshold to two isometry types. Both physical formulas have checked refutations. [Five-cube lists and their physical representatives](../../phase19/catalogue/five.json) · [High-edge census completeness](../../phase64/censuscheck/README.md) · [Raw direction scans](../../phase68/joint/catalogues.json) · [Five-hole geometry and DRAT checks](../../phase68/cuts/inputs.py)

## Lower bound and exact interface

The file of raw endpoints has 33 blocks in increasing \(k\). Each starts with \(k\) on its own line and then one line for each selected unordered pair of vertices from 0 through 63. Bit 5 is the vertical axis. Python and Lean independently decode every edge table and check all 240 squares per table. [Original endpoints](graphs.edges) · [Direction counts, occupancy histograms, origins and input hashes](graphs.json)

For \(0\le k<4\), start at the four-hole realization and restore \(4-k\) vertical edges, removing the five upper-layer star edges at each restored position. This avoids a new vertical square. The stars have no common edge. The original four-, five- and six-hole realizations come from the three stored physical prism instances. For \(7\le k\le12\), choose a 132-edge graph with the required direction count and move that axis to bit 5. For larger \(k\), delete further vertical edges of the twelve-hole graph. [Prism examples](../../phase68/cuts/prisms.json) · [132-edge catalogue](../../phase64/census/atlas132.json.gz)

`Quarter69.exact` gives both the universal upper bound and a physical graph attaining it for each \(k\). The module imports only Lean 4.19.0's standard library. Its structure `UpperInputs` explicitly assumes the ceilings 56 and 132, the high-edge axis bound, and the five-hole bound. `Quarter69.slotCap` and `Quarter69.upper` have only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The unconditional finite witness checks `Quarter69.endpoints`, `Quarter69.columns` and `Quarter69.attains` use `Lean.ofReduceBool`. The entire theorem includes this axiom. The catalogue completeness arguments and earlier native prism computations remain separate inputs. [Lean source](Quarter69.lean) · [Clean compile, hashes and printed axioms](lean.json)

## Reproduction

From this directory, run

~~~sh
python3 -B graphs.py
python3 -B replay.py --lean /absolute/path/to/lean
~~~

The second command also regenerates the examples in memory and compares them to the archived raw file. The option `--lean-only` skips regeneration from the two source catalogues. The runner compiles in a new temporary directory containing only the raw edge list and the Lean file, without an ambient Lean search path. The first Python check took 0.0312 CPU seconds. A clean single-threaded Windows Lean check took 1.953 CPU seconds and 2.142 seconds elapsed.
