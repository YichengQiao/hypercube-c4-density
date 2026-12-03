# One complete Lean proof for an eight-cube parity class

No square-free graph with at least 683 edges has the even-square set represented by the zero-based row 491 of [the 3,521-row ledger](../../phase56/ledger/remaining.txt.gz). The edge addresses in the row are

```
5 13 69 260 262 263 267 271 324 326 334 833 834 839 1283
```

Address $8x+i$ denotes the edge from $x$ to $x+2^i$, where bit $i$ of $x$ is zero. Let $T$ be the displayed set. The even-square set consists of the squares containing an odd number of edges of $T$. The set has size 53. The cube geometry, the literal set, and the conclusion are checked in Lean. The row number and the lookup in the earlier archive are checked separately in Python. Five directions meet $T$ an odd number of times. The older profile-A parity exclusion therefore applies to this row. Here the exclusion works for **all** profiles. This upgrades one earlier computational exclusion to a proof from the physical edges. It does not increase the number of distinct rows ruled out by earlier computations.

## Proof

Write $U=G\cup T$. The [physical double count](../../phase57/physical/Balance.lean) equates three times the number of edges of $U$, plus its total degree charge and its opposite-pair square count, to 2,048 plus its empty and full square counts. The degree charge at degree $d$ is $(d-5)(d-6)/2$. Under the prescribed parity, $U$ has no empty square. A full square of $U$ must meet at least two switches. Thus the number of such full squares minus three times $|T\setminus G|$ minus the charges is at least one.

The retained score includes all 26 potential full squares, all 15 switch costs, six opposite-pair penalties, and the high-degree charge at vertex 104 alone, equal to one at degree seven and three at degree eight. The score additionally subtracts 27 per forbidden full square of $G$ on five specified squares and per parity failure on thirty specified squares. These two penalties vanish for every candidate graph. All discarded costs are nonnegative. The retained score must still be at least one.

[Leaves491.lean](Leaves491.lean) interprets the 83 tables as evaluations of these physical terms. The full objective equality is `Physical57.Row491.physicalScore`. Eliminate a bit by upper-bounding the sum of the factors that use it by the maximum over its two values, keeping the remaining arguments fixed. The Python generator found a final upper bound of zero, using 66 variables, width nine and 6,306 input assignments across the elimination steps. The kernel checks all inequalities and their assembly in `Spin491.score_nonpositive`. Together with `Physical57.Row491.score_positive`, this proves `Physical57.Row491.excludes_atLeast` and `Physical57.Row491.excludes` in [Excludes491.lean](Excludes491.lean).

[Chart491.lean](Chart491.lean) sends $v$ to the permutation of $v\mathbin{\mathrm{xor}}33$ whose output bits read positions $[4,5,7,3,6,1,2,0]$. It checks the edge permutation, face incidence and the resulting literal 53-square list. `Physical57.Row491.canonical_orbit_excludes` excludes that list for exactly 683 edges after any relabeling that permutes physical edges and preserves squares. The relabeling conditions hold in particular for cube isometries. The chart's minimality among canonical keys is unnecessary. Neither nearest-repair assumptions nor a global upper bound are used. The final Lean theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

From this folder, with Python and Lean 4.19.0 installed, run

```sh
python3 -B replay.py --check-lock
python3 -B replay.py --lean /absolute/path/to/lean --receipt /tmp/row491.json
```

The first command checks source hashes only. The second builds all 32 modules into an empty temporary folder. The lock uses relative paths for the new files and references the earlier phase 56 and 57 sources. No SAT package or generated binary is needed.

Optional standard-library checks regenerate the supplied text and check a physical control using [Minamoto's 682-edge graph](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json).

```sh
python3 -B generate.py
python3 -B chart.py
python3 -B control.py
```

The control toggles $T$ in that graph, giving 679 edges with 11 four-cycles. Toggling the incident edges at vertices 40, 160, 232 and 49 gives **665 edges and zero four-cycles**, with the same 53 even squares. The checker reconstructs all 1,792 squares from their diagonals. The control makes no claim of optimality.

## Costs

The original clean build of the 28 modules through `Excludes491` used 261.294 core seconds, 260.522 wall seconds and 2,562,252,800 bytes peak working set. A second process built the three earlier relabeling modules and the chart, reusing the fresh intermediate objects and repeating the final raw theorem. The summed process times across both builds were 413.825 core seconds and the largest single-process peak was 4,807,233,536 bytes. Some execution overlapped. See [cold.json](cold.json) and [chart-receipt.json](chart-receipt.json). Source regeneration, the controls and the preliminary choice of constraints are excluded from these figures. The final single-command driver combines the same two tested builds.

