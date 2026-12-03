# At 55 defects the least incidence cannot be 13

In a hypothetical square-free 683-edge subgraph of $Q_8$, let $D$ be the number of even squares and $v_i$ the number using axis $i$. If $D=55$, then $\min v_i\le11$. The premise used from the earlier global distance argument is that every fully odd repair has at least 15 edits. The new computation is native. [A separate calculation at eleven](ELEVEN.md) sharpens the bound to nine with further assumptions.

The pure Lean 4.19 theorem `Minima83.five` gives the five distinct minimizing axes used below, for any list of eight distinct labels carrying odd numbers at least 13 with sum 110. It is a counting lemma only. Run `lean -j 1 Minima83.lean`. The reported axioms are `propext` and `Quot.sound`.

## The minimizing facets

Each $v_i$ is odd, since each horizontal seven-cube has an even defect count. Their sum is 110. If all are at least 13, at least five equal 13. Choose any minimizing axis. Write $a\le b$ for the two horizontal defect counts, so $a+b=42$.

The phase 82 [radius](../../phase82/radius/README.md) and [intermediate](../../phase82/mid/README.md) algorithms apply with required distance 15. Of 88 necessary rows, 12 have $a=6$ and lower minimum repair length one. Set these aside. All other 76 rows are covered here and yield only 259 repair charts before identifying actual 55-square sets, and 52 afterward. All 52 fail the necessary physical wedge score. The count includes 1,905 refinement nodes. Thus **every** minimizing axis of the hypothetical graph must have a six-defect side, admitting a one-edge repair.

In `pilot.py` the overlap with the upper copy $H$ is at least $(15-13)/2=1$. Use one, two or three anchors according to the actual overlap, up to three. With a single anchor the lower list contains all rooted lower words, indexed by their axis totals. The total of a word on an axis is its number of physical toggles plus the number of its horizontal defects using that axis. Adding lower and upper totals, then subtracting twice the count of common toggles in that direction, gives the actual incidence. The one-anchor case knows the unique common direction. In an earlier optional bound, the upper total before fixing the shore is at most the total of $B$ plus the shore size on each axis. After fixing the shore, subtract the two endpoints of every internal shore link and twice each boundary hit of $B$ in the corresponding direction. This gives the exact upper total, since $H=B\triangle\partial S$ and the cut does not change the horizontal defects. To meet lower bounds of 13 even before subtracting the common toggles, the sorted upper totals must suffice against some oppositely sorted lower totals. Pairing the least upper with the greatest lower, and so on, is necessary by the pigeonhole principle.

## Five one-edge restrictions

Choose five distinct minimizing axes and a six-defect side $F_i$ for each. Let $e_i$ be its single correcting edge. For each chosen $j$, copy $e_j$ across $j$ and toggle the 13 horizontal slots opposite the defective crossing squares. This yields a correcting word $W_j$ of size at most 15, with no vertical edits in direction $j$, by the three-cube parity identity. The floor 15 forces equality, so the copy of $e_j$ must still belong to the opposite layer. All vertices of $W_j$ have degree at most four since otherwise a vertex-cut switch shortens it.

For $i\ne j$, the two words $W_j|_{F_i}$ and $\{e_i\}$ differ by a vertex cut on $F_i$. On its half $F_i\cap F_j$ the cut has size at most two, since both words restrict there to at most one edge. The cut is empty by the minimum cut size six in $Q_6$. Its potential is therefore constant on this half.

If $e_i$ uses direction $j$, this is the only cut edge in that direction. The potential on the opposite half is the same constant except at the copy of one vertex. Thus the six internal edges there incident to this vertex belong to $W_j$, impossible. Otherwise the cut has no edges in direction $j$ and the entire potential is constant. We have proved
$$W_j|_{F_i}=\{e_i\}$$
for all five $i$, including $j$ by construction. Moreover the $e_i$ are distinct. If $e_i=e_j$, its copy across $j$ also lies inside $F_i$, contradicting the displayed identity.

Fix one $W_j$. Its cancellation $\sum_f\lfloor |f\cap W_j|/2\rfloor$ is $(7\cdot15-55)/2=25$. Deleting any $e_i$ costs at most one unit since all but one of its incident squares lie inside $F_i$, where no other edits occur. This remains true after any of the other four deletions. We obtain ten edges of maximum degree four with cancellation at least 20.

`core.cpp` proves there is no such ten-edge set. In an $n$-edge set of cancellation $c$, at least one deletion loses at most $\lfloor2c/n\rfloor$, since the sum of all losses is at most $2c$ square by square. The remaining guaranteed cancellation is nondecreasing in $c$. Starting from a single edge up to symmetry, try **all** edges at each extension and retain every set meeting the backward threshold and the degree limit, up to cube isometries. The numbers at sizes 2 through 10 are $2,4,5,40,21,36,26,57,0$. This is the contradiction.

## Reproduction

With the adjacent phase 82 release sources on Linux/WSL, Python 3.10+, GCC C++20 and x86 BMI2/POPCNT, run `python3 -B replay.py`. No SAT solver or GPU is used. The replay regenerates the seven-cube inputs and geometry, compares the complete coverage ledger, and verifies the 52 successful plans. No class in this calculation matches a reused radius representative. The prior global distance floor remains separate. See `cold.txt` for timings. This does not claim a Lean proof.
