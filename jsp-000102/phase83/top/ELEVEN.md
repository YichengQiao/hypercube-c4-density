# At 55 defects the least incidence cannot be 11

In addition to the separate [thirteen exclusion](README.md), the following calculation rules out $\min_i v_i=11$ for all square-free 683-edge graphs on $Q_8$ with $D=55$. The geometric and density checks are native and use no directional count profiles. Together the two calculations force $\min_i v_i\le9$. They provide no exclusion at nine.

The established project hypotheses used here are the distance floor 15 for **all** square-free 683-edge graphs on $Q_8$, the absence of a four-edge transversal of their empty squares, and their having at least nine empty squares. The unrepaired square-free graph is denoted $G$. The argument needs the floor even for graphs with different defect counts. The upper bound 682 on the number of edges of fully odd graphs follows from the wedge count below. This directory neither verifies the earlier hypotheses in Lean nor includes a formal translation of its finite enumeration.

## Coverage

The same seven-cube gluing and physical defect keys as in the thirteen computation give 111 necessary rows. The first 101 allow a minimizing axis with a minority count $a$ from 12 through 22. All such axes are eligible to serve as the pivot. Among the 1,043,417 returned charts there are 476,453 distinct defect patterns up to cube isometry. The table assigns each pattern to its first occurrence under the processing order. All returned charts have 15 edits.

| Minority count | Charts | Newly encountered patterns |
|---:|---:|---:|
| 14 | 24,745 | 24,292 |
| 16 | 197,383 | 161,066 |
| 18 | 205,714 | 137,353 |
| 20 | 118,384 | 40,704 |
| 22 | 94,086 | 32,720 |
| 12 | 403,105 | 80,318 |

Physical checking rejects all 476,453 classes. The ten other parameter rows have $a=10$, $b=34$, $k=2$ and an upper minimum length from 9 through 13. For the seeds of defect count 34, `rare.py` requires the last added edge to have smallest deletion loss. Such an edge can always be peeled and loses at most the average bound $2C/n$, with $C$ the collision count at length $n$. The remaining set is still minimum for its own defects. Existence of a growth history obeying this additional test follows by successive peeling.

The separate upper-length-9 computation and the combined other four lengths together yield $12,638+112,080$ charts, or 119,003 patterns. Count the incidence and two horizontal defect counts for each axis of each pattern. If any minimizing axis has a minority count other than 10, the pattern is covered by the first part, since the other possible minority counts are exactly the six in the table. This conditional second test in `parity.cpp` leaves 3,300 disjoint new classes, all rejected. It does not assume that a graph has a unique minimizing axis.

## Why the 15-edit density check applies

`field83.py` instantiates the phase 80 [deletion and propagation test](../../phase80/connected/README.md) with the expected defect count changed from 53 to 55. In particular it imports **no** conclusion that all edits have positive loss or that all switches are connected.

For every actual $G$ having a represented syndrome, toggle the displayed word to obtain an all-odd graph $H$. Let $r$ edits be deletions in passing from $H$ to $G$, with the other $15-r$ additions. Every empty square of $G$ contains a deletion, so $r\ge5$. Write $q(d)=(d-5)(d-6)/2$. The wedge identity gives
$$
\sum q(d_H)=2048-3|H|=44-6r.
$$
This is shared equally between the shores because each three-edge square has one occupied wedge per shore, and the degree sum is the same on each shore. Thus $r\le7$ and each shore pays $22-3r$. Every square of the union $U=H\cup G$ is nonempty, so the wedge identity gives
$$
F_U=1+3r+O_U+\sum q(d_U),
\qquad
Z_G-O_G=1+\sum q(d_G).
$$
Here $F,Z,O$ stand for counts of full, empty and opposite-only squares. These bounds, including their constants, depend only on the cardinalities of $H,G,U$.

Every full union square has a deletion and an odd number of additions. Each deletion has at least two private full union squares (each containing no other deletion). Otherwise restore that deletion and cancel one addition on the only dangerous square, or any addition if none exists. The resulting square-free graph still has 683 edges but lies within 13 edits of $H$. Each private square has two or four edits. Hence a deletion meets at least two squares of even positive edit count. The total number of squares with at least two edits is at most $(7\cdot15-55)/2=25$, within the phase 80 worker's limit of 26.

The marker enumerates every allowed deletion mask. The checker branches on possible full union squares. The only optional type has one deletion and one addition with two unedited spots, whose statuses coincide by source parity. It propagates all allowed odd source words, source spin equalities, the three degree budgets and the earlier source-field and endpoint inequalities. The star tests use the universal distance floor. Limits preserve a branch for further checking. Here 32,467,257 marked cases require 101,130,348 propagation nodes. In one batch a row at depth 20 needs further checking, resolved by 159 nodes at depth 55. The terminal ledger has no survivors.

For clarity, the signed source matrix $S$ has entry $2H_{xy}-1$ at neighboring vertices and zero elsewhere. The two length-two paths across any square have opposite signs. Thus $S^2=8I$, and $S\mathbf1=2d_H-8$ gives $S(d_H-5)=12-2d_H$. At a missing edge $xy$ of $H$, the number of transverse directions with both incident arms present is $d_H(x)+d_H(y)-7+n_{xy}$, where $n_{xy}$ counts those with both arms absent. With both arms present the opposite edge is also present by oddness. At an addition these directions correspond exactly to full union squares with no other addition.

## Replay

Run `python3 -B eleven.py` under Linux or WSL. This requires the same project sources as `replay.py`, and `phase80/connected/{field.py,tight.py,mark.cpp}`, `phase80/broad/geometry.hpp` and `phase79/lights/local.cpp` at their original relative locations. The code uses no external solver or database. A clean run regenerates the inputs, all charts, their complete geometric keys and the 194 blocks of field decisions in a temporary directory. `eleven.gz` binds the geometric metadata, stream digests and exact block counts. `eleven-cold.txt` records the resource use. The file is a native replay ledger, not a Lean refutation.
