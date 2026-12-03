# Exact widths around the 679-edge obstruction

Fix any subset of at least two complete direction columns of [the 679-edge graph](../../phase75/plus/audit/outside.edges). Arbitrarily reselect every other edge of the eight-cube subject only to avoiding four-cycles. The maximum is at most 682, with equality exactly for the frozen set $\{3,7\}$ in zero-based, least-significant-bit-first coordinates. In particular, a 683-edge graph has to differ from this input in at least seven directions. This tests equal columns, including their missing edges. It does not restrict the profile or square parity of candidate graphs.

Each entry in the table counts frozen subsets having the indicated **exact** optimum.

| Free axes | 679 | 680 | 681 | 682 |
|---:|---:|---:|---:|---:|
|0|1|0|0|0|
|1|8|0|0|0|
|2|28|0|0|0|
|3|54|2|0|0|
|4|61|8|1|0|
|5|37|15|4|0|
|6|9|12|6|1|

The [682-edge optimizer](best.edges) recovers [the earlier graph](../../phase74/walk/A682.edges) by nine switches. It has 12 even squares. Adding the edge $(0,1)$ creates five four-cycles.

## Certificate

Give every physical edge $(x,x+2^a)$, where bit $a$ of $x$ is zero, the sparse code $8x+a$. Fix a board. Count the $n$ positions either mutable or selected in a frozen column. Assign nonnegative integral weights to squares wholly inside these positions. Every weighted square must lose at least one mutable edge. Let $s$ be the sum of square weights, and let $l_e$ be the sum of the weights incident to a mutable edge. For the scale $B=100000$ the number of missing mutable edges is at least
$$\left\lceil\frac{s-\sum_e\max(0,l_e-B)}{B}\right\rceil.$$
Indeed, charge to every missing mutable edge its incident weights, then cap the charge at $B$. [check.py](check.py) reconstructs all squares from endpoints, checks this numerical bound and verifies a matching primal graph on each board. The [frozen search data](proof.json.gz) give zero-based lexicographic $(x,a,b)$ square indices with $a<b$, their weights, and seed toggles.

[Outside76.lean](Outside76.lean) imports only Std. Its graph predicates are defined on the actual sparse addresses. An eligible coordinate square must contain a missing edge. Each budget or incident edge weight is a signed transaction. Sorting by edge key preserves the sum. Grouping transactions with the same key gives the sum of positive excesses as an upper bound on the charged total. The generic theorem `Outside76.upper` uses only `propext` and `Quot.sound`. The universal theorem `Outside76.exactMax` checks the upper and lower bounds on all 247 boards and characterizes exactly which attain 682. This step additionally trusts `Lean.ofReduceBool` for compiled finite computations. There is no extremal input or trusted solver optimality report. The integer script checks the seed bitset and winner bitsets against the physical lists. The first line of `prices.txt` encodes the seed as a single integer with bit positions equal to edge codes. The next 256 lines are indexed by the frozen-axis mask. A valid line gives the optimum, witness bitset and all prices packed as $16384w+2048b+256a+x$.

## Replay and scope

    python -B screen.py
    python -B check.py
    lean -j1 ./Outside76.lean

The final generation with HiGHS 1.16.0 took 8.42 CPU seconds, the integer replay 0.16 seconds and the measured Lean 4.19.0 run 11.27 CPU seconds, 11.31 elapsed seconds, with a sampled peak working set of 301,543,424 bytes. [lean.json](lean.json) locks the source and data. These times exclude exploratory and intermediate runs. The optional `make.py` regenerates the search data, using linear optimization and integer optimization for a primal witness when needed. Run it only in a scratch copy because optimal dual and primal solutions may vary. `check.py --record` then renders the Lean data.

The [one-fixed-column relaxation](single.py) uses two-sheet slot capacities on subfaces through the fixed axis, including the [six-cube prism capacities](../../phase69/quarter/README.md). The [eight floating-point estimates](single.json) range from 686.02 to 690.93. These supply no additional exclusion. The seven- and eight-mutable-direction cases remain unproved. Uncertified exploratory LP sweeps, including an experiment with deletions outside the mutable directions, cost about 86 CPU seconds and are not used in the theorem.
