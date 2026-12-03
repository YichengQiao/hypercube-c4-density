# Five final refutations for a minimum-one crossing axis

The five physical parity classes **77, 858, 859, 860 and 1354** admit no square-free 683-edge subgraph of $Q_8$. These are zero-based IDs in the stage-48 fifteen-switch list. Its preceding calculation reduced all 1,491 classes with 53 even squares, nearest odd repair of size 15, and minimum directional crossing count one, to these five. Each has a unique minimizing axis with 24 and 28 horizontal even squares on the two shores. Combining the two calculations excludes this entire minimum-one branch. Other directional minima and other numbers of even squares have separate coverage. [Upstream census and prior eliminations](../fifteen/README.md) · [Five independent C proof-checker results](verified.json)

| ID | Final formula | Variables | Clauses | Loss scale | Loss budget | Solver conflicts | Solver CPU seconds |
|---:|---|---:|---:|---:|---:|---:|---:|
| 77 | Exact physical score | 13,122 | 48,156 | 4 | 0 | 1,262 | 0.203 |
| 858 | Strengthened physical score | 39,300 | 160,617 | 2 | 10 | 30,822 | 7.703 |
| 859 | Strengthened physical score | 41,332 | 173,837 | 2 | 12 | 31,956 | 9.281 |
| 860 | Strengthened physical score | 40,007 | 166,372 | 2 | 11 | 42,870 | 9.734 |
| 1354 | Exact physical score | 26,831 | 106,712 | 4 | 1 | 4,403 | 1.953 |

## Exact edge and degree semantics

For each listed 15-edge word $T$, start from the edge bit given in direction $i$ by the parity of coordinates below $i$, and toggle the edges of $T$. This reference has exactly the specified 53 even squares. XOR the reference on each edge $xy$ with $s_x\oplus s_y$ for 256 vertex bits. Every graph with this square syndrome occurs: the difference from the reference has zero parity on all squares and hence integrates along coordinate paths. A simultaneous flip of every spin preserves all edges, so the formula fixes one spin. The source mask described below always refers to the specified physical $T$. [Representatives](../fifteen/classes.json.gz) · [Physical-sign and degree factors](../seventeen/duals.py)

Let $m$ be the number of edges, $Z$ the number of empty squares, $O$ the number having exactly two opposite edges, $F$ the number of full squares, and $Q=\sum_x(d_x-5)(d_x-6)/2$. Counting wedges gives $3m-2048=Z-O-Q+F$. The score used here is $4(Z-O-Q)-4000F$. At most 53 squares can be empty or full, so any assignment with $F>0$ scores below four. When $F=0$, the score is at least four exactly when $m\ge683$. Thus the exact physical-score encoding is equivalent to the existence question on the specified syndrome. This equivalence does not require a conjecture about the degree distribution. [Wedge calculation](../../phase47/charge/README.md) · [Direct full-cube controls](control.py)

The coarse maximum $U$ is computed by eliminating one spin at a time. For a fixed assignment, subtract the value chosen in an elimination bucket from the best value in that bucket. The sum of these nonnegative losses is $U$ minus the actual coarse score. At each of all 256 vertices the exact encoder adds the difference between its true $4q(d_x)$ and the lower charge already included in the coarse table. The table includes all eight physical neighbours and the vertex itself. Each difference is checked entrywise nonnegative. Together the two sets of losses telescope to $U$ minus the exact physical score. The code divides costs by their greatest common divisor, restricts every loss with a Boolean decision diagram, and bounds their binary sum by $\lfloor(U-4)/\mathrm{scale}\rfloor$. The strengthened formulas use a forward unary counter: an actual partial sum of at least $j$ forces its threshold bit, and any legal total extends by setting all threshold bits to their true comparisons. Both counters therefore encode the same upper limit on real assignments. [Exact encoder](encode.py) · [Unary encoding and additional clauses](strong.py)

## Why the three extra families of clauses hold

1. **Deletion roles.** For an exactly 683-edge target $G$, let $H=G\mathbin\triangle T$ be its fully odd comparison graph and $r=|H\setminus G|$. Then $|H|=668+2r$. The fully odd extremum of 682 gives $r\le7$. Each empty target square contains a deleted comparison edge, and four physical edges cannot meet all empty squares of a 683-edge graph, so $r\ge5$. The formula counts the target-absent positions of $T$. [Four-edge transversal proof](../../phase38/four-audit/README.md) · [Roles and source-size bounds](../roles/README.md)
2. **Empty squares.** The previously proved universal lower bound is $Z\ge9$. Only the 53 marked squares can be empty. The formula recognizes emptiness exactly by the conjunction that all four edges are absent and permits at most 44 nonempty marked squares. [Physical exclusion of eight empty squares](../../phase37/eight-terminal/README.md)
3. **Blocking a proposed addition.** By the upper bound of 683 of Zhou and coauthors, a 683-edge target is maximal under adding one edge. Hence every absent edge $e$ has a blocking square whose other three edges are selected. Such a square has odd occupancy. If it is the only blocker, substituting $e$ for any of its three selected edges $q$ gives another square-free 683-edge graph. Let $b_p$ count marked squares incident to physical edge $p$. The seven squares incident to each of $e,q$ share their single, odd blocking square. Toggling both changes parity on twelve squares and the new even-square count is $53+12-2(b_e+b_q)$. If $b_e+b_q\ge7$ this contradicts the established global lower bound of 53. The affected clause then requires a different blocker. These tests allow every exactly 683-edge realization of the class. The fully odd and unrestricted upper bounds have different roles in this derivation. [Replayed eight-dimensional upper-bound calculation](../../phase9/upper/README.md) · [Global defect lower bound](../../PHASE46.md)

There is also a separate proof for 858, 859 and 860 based on source/target roles and the physical full squares of the union. Its final seven marked masks all have $r=5$. Each forces 16 union-full squares and an impossible vertex degree. That proof supplies a second terminal for the same three IDs. [Role proof and independent seven-mask check](../roles/README.md)

## Reproduction and costs

From this directory, under Linux or WSL with Python, NumPy and a C compiler, run the following. The solver is unnecessary for proof replay.

~~~sh
python3 -B control.py
python3 -B verify.py
~~~

The control evaluates 45 spin assignments, nine per chart, using the physical degrees and all 1,792 coordinate squares in each case. It checks the exact score against the bucket and degree losses, including assignments with full squares. The verifier regenerates the five successful formulas, checks the archived DIMACS bytes, hashes each decompressed DRAT trace, compiles the project's C version of DRAT-trim, and requires `s VERIFIED` on all five traces. It also checks that the five expected IDs occur. The archived verification run used 13.261 CPU seconds, 12.797 wall seconds, and 124,572 KiB peak recorded RSS. Five traces occupy 13,621,906 compressed bytes and 60,861,965 decompressed bytes. The certificate hashes are listed individually in the receipt. [Full physical controls](control.json) · [Checker and hashes](verify.py) · [Measured replay](verified.json)

The five successful CaDiCaL 1.9.5 runs used 28.874 CPU seconds in total according to their discovery receipts. Initial exact-score probes on 858, 859 and 860 reported UNKNOWN at requested budgets of 16,000 conflicts, and used another 7.562 CPU seconds. Those trials supply no exclusion. The successful strengthened probes requested 42,000, 42,000 and 105,000 conflicts respectively. Discovery uses Python-SAT and the frozen CNF files. [Discovery driver](solve.py) · [858 receipt](strong-858-result.json) · [859 receipt](strong-859-result.json) · [860 receipt](strong-860-result.json)

