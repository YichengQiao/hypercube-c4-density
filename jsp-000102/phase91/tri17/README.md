# Three crossing defects and a horizontal repair of length 17

A square-free graph in the eight-cube has at most 682 edges if it satisfies all four conditions below.

* Exactly 59 coordinate squares contain an even number of edges.
* The shortest sequence of edge toggles making every square odd has length 17.
* The smallest number of even squares using any one axis is three.
* Some shortest sequence avoids some axis attaining that minimum.

The result applies to all directional edge counts. The geometry and most score decisions are native computations. A separate Lean theorem applies to **any** number of defects and covers the final 207 classes directly from the graph.

## Geometry

Call the avoided axis vertical and project the three defective squares using it to three horizontal slots $P$. By the [copying argument](../../phase82/high/README.md), a repair of either seven-dimensional shore with $l$ toggles gives a full repair of length at most $2l+3$. Both shore minima are therefore at least seven. If one equals seven, take its shortest repair and its copy toggled on $P$. The split must be $7+10$. Otherwise the assumed horizontal repair splits $8+9$ and its smaller side is shortest on that shore. The smaller repair has maximum degree at most three, the larger at most four, by toggling single-vertex cuts.

The two lists of horizontal slots differ exactly on $P$, so they have seven slots in common. Their horizontal defect counts sum to 56 and are both even. For each smaller-side count from 0 through 56, [geo91.py](geo91.py) adapts the [phase 85 geometry](../../phase85/triple17/README.md) to these parameters. One side is generated first using the [reverse deletion thresholds](../../phase81/axis/). For each seven-slot overlap try all combinations of exterior slots of the required size. Each remaining slot can change the horizontal defect count by at most six. Discard explicit strict shortenings and smaller crossing counts. Compare whole lists of transformed squares for isometry, allowing rotations of the distinguished axis. The terminal arguments use the defect pattern alone.

The 11 nonempty groups yield 706,435 charts and 532,236 isometry classes. [geo.json](geo.json) and [key.json](key.json) record counts and digests. The physical incidence check in [replay.py](replay.py) reconstructs each chart's defects, split, overlap and minimum from the 1,792 squares. Geometry completeness still relies on the generation and grouping arguments.

## Score decisions

Use the [phase 91 score calculation](../radius/README.md) with words of length 17. Let $Z,O$ count empty and opposite-pair squares and $Q=\sum_x q(d_x)$, where $q(d)=(d-5)(d-6)/2$. Square-free graphs of size at least 683 have $Z-O-Q\ge1$. Vertex switching spans all graphs with the specified defects. Full squares pay 60, exceeding the total possible rewards. Local degree charges with unspecified spokes are minimized over their completions. A row fails the test only with a certified upper bound below one or exhaustive elimination of the remaining assignments within the score gap. Reaching a resource limit leaves the row open.

The seven successful plans exclude 506,651, 23,441, 1,675, 256, 2, 2 and 2 classes respectively. The 532,029 accepted decisions used 2,823,993,396 search nodes. [scores.json](scores.json) lists all shard timings and plan parameters. [scores.gz](scores.gz) stores one 13-byte little-endian record per representative, in order, with Python struct format **<BhBHHIB**. The fields are plan number, score maximum, width, extra count, initial charge, nodes and depth. Plan zero identifies a Lean terminal. The positive plans have zero unexcluded leaves and a completion flag of one. The full replay compares every retained field.

## Three horizontal toggles

**Sparse91.three** gives the 682 bound for a square-free graph $G$ whenever at most three horizontal edits give a graph $R$ with both shores fully odd. To see why, assume at least 683 edges. **Sharp76.threeDeletions** forces three deletions from $G$ and no insertions. Write $r$ for their number and $W$ for the number whose two endpoints have their vertical edges present.

Compare the total number of ordered pairs of incident directions with equal selection bits in the two graphs. In a horizontal square $G$ contains the odd pattern of $R$ and cannot be full. Hence its contribution cannot increase over that of $R$. For a pair using the vertical axis, sum over both endpoints of each deleted edge. A positive increase requires both vertical edges and is at most two per ordering. Expanding the degree count gives **Sparse91.drop**,
$$3r+Q_G\le Q_R+W.$$
For $d\le d'$ the inequality $2q(d)+d\le 2q(d')+d'+(5-d)_+^2$ then gives **Sparse91.squarePrice**,
$$4r\le\sum_x(5-d_R(x))_+^2+2W.$$
Write $Q_R+Q_{\rm fold}=4+6p$ by **Sectors76.entire**. **Budget76.cost** gives $Q_R+2W+p\le10$ at $r=3$. **Extra91.bound** bounds the sum of squared deficits by $Q_R+p+1$. Thus $12\le11$.

**Sparse91.pattern** removes all toggles in a chosen direction before applying this result. **Words91.bound** accepts physical edge lists. Of the 207 exceptional rows, 174 were selected by the matching test and 33 by inspecting the remaining words. All 207 have at most three slots outside a single axis. **Tri17Data91.valid** checks the actual table in the kernel. **Tri17Data91.terminals** bounds every free graph represented by any listed word. [export.py](export.py) compares the Lean source with the physical list, including indices and axes. The correspondence with the computed catalogue and the other 532,029 decisions remain external to Lean. **Find91.center** supports the separate four-deletion theorem and is unnecessary for this catalogue.

## Reproduction

Keep the project's phase 81, 82, 83, 85, 86 and 91 sources in their original relative locations. In this directory use Linux or WSL, Python 3.10+, GCC with C++20 and x86-64 AVX2, BMI2 and POPCNT. Enable Python assertions and leave CUBE48_EMIT_PLAN unset.

~~~sh
python3 -B export.py
python3 -B replay.py check
python3 -B replay.py cold
~~~

The first two commands inspect stored data. The third rebuilds the whole geometry in a temporary directory, checks all exceptional words and repeats 505 decisions using the scalar implementation and wider integers. It samples every successful plan and exhausts the three smallest. [cold.json](cold.json) records 103.24 process-plus-child CPU seconds. Initial geometry and grouping took 36.11 and 25.20 CPU seconds. Pricing shards including unsuccessful attempts took 1,303.94 CPU seconds. These timings exclude separate pilot runs and Lean builds.

For a second complete calculation of all 532,029 successful native decisions, use the following command. The recorded cold run used the scalar sample.

~~~sh
python3 -B replay.py all
~~~

With Lean 4.19.0, compiled upstream modules and the current directory on LEAN_PATH, run

~~~sh
lean -o Sparse91.olean Sparse91.lean
lean -o Words91.olean Words91.lean
lean Tri17Data91.lean
lean Find91.lean
~~~

The imports include Matching91, Extra91, Rows91, FourCycle91 and Sectors76. The printed axioms of the terminal theorem are propext, Classical.choice and Quot.sound.
