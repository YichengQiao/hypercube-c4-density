# A single vertical edit at minimum crossing seven

Let $G$ be a square-free 683-edge graph on $Q_8$ with exactly 53 even squares. Suppose the smallest number of even squares using any direction is seven. Fix any direction attaining this minimum. Among all nearest fully odd repairs, **the fewest edits in this direction cannot be one**. The computation applies to all direction profiles. It does not dispose of zero or two vertical edits.

## Physical geometry

The distance is 15. Choose a nearest word minimizing the vertical edit count, and suppose the single edited site is $s$ in the projected $Q_7$. Let $A,B$ be the two horizontal words, with $n=|A|\le |B|=m$, $n+m=14$. At $s$ each horizontal degree is at most two. Otherwise toggling the eight-edge star shortens the word or ties its length and removes the vertical edit.

The seven-edge projected star $R$ at $s$ and the words $A,B$ satisfy $|A\triangle B\triangle R|=7$, since this symmetric difference lists the crossing defects. Put $H=B\triangle R$ and $k=|A\setminus H|$. Counting the symmetric differences gives $k+7=n+|B\cap R|$. It follows that $5\le n\le7$, $7\le m\le9$ and $0\le k\le2$. The case $k=2$ requires $n=7$ and exactly two edits of $B$ at $s$. [OneSeven81.lean](OneSeven81.lean) proves this arithmetic from arbitrary common lists of physical slots and the displayed premises. Its theorem `OneSeven81.budget` uses only the three standard axioms. The geometry and terminal sweep below are native computations.

The horizontal defect counts sum to 46 and are both even since each edit changes six horizontal squares. Label the smaller count $a$, independently of which word is shorter. [geometry.py](geometry.py) examines every even $0\le a\le22$ and size $5\le x\le9$ at that side satisfying the two elementary incidence limits. This gives 45 rows. It regenerates the possible supports using [upper.cpp](../axis/upper.cpp), as justified in the [axis analysis](../axis/README.md). The minimum-loss growth in that routine uses horizontal cancellation $3x-a/2$. Stars with more than four edits or adjacent four-edit stars joined by an unedited edge would yield shorter full repairs. The seven-cube supports are never assumed to be shortest *within* one facet. Empty smaller-defect catalogues eliminate 34 rows.

For each remaining row, [light.cpp](light.cpp) fixes the larger word $B$ and tries every site, retaining one decomposition for each projected $H$ up to isometry. To see why this is safe, flip the eight-edge star at $s$ on the $B$ side, removing the vertical edge and replacing $B$ by $H$. This intermediate word has unchanged parity. If another decomposition gives an isometric $H$, transport $A$ along the same projected isometry and undo the other star flip. The resulting word is again shortest with exactly one vertical edit. The two-arm restriction therefore still holds.

The $n-k$ inside edges of $A$ are an arbitrary subset of $H$. An outside edge is on a crossing defect, so its guaranteed positive loss requires a cofacial horizontal edit. If there is only one outside edge it must share a square with an inside edge. With two, the cofacial connectivity of the entire word guarantees an order in which each new edge attaches to the placed word. An attachment may be horizontal, via the one vertical edit at $s$, or to a parallel edge of $B$. The program includes all three possibilities. Each new pair of edges can supply at most one cancellation. At the last step we check directional counts, positive loss for every edit and on alternatives from four-edit stars, and the copying bound $2u+v\ge15$ for both horizontal sizes $u$ at axes of crossing count $v\le9$. Indeed copying either word onto the other shore and symmetric-differencing the crossing defects there gives a full repair of size at most $2u+v$.

## Result and dependencies

The full geometry tested 944,479 placements. The 72,092 normalized words counting separate rows merge to 69,265 distinct normalized words. Different words may represent the same parity class. The [physical density worker](../../phase80/connected/README.md) takes all these words without further cut or syndrome filtering.

| Step | Remaining roles |
|---|---:|
| Deletion masks meeting the private-square and total capacity requirements | 12,558,879 |
| Field depth 6 | 36,287 |
| Field depth 18 | 16 |
| Field depth 30 | 0 |

The last stage examined 9,350 nodes. A bounded search retains any unresolved role. The inherited hypotheses include the distance floor 15 for every 683-edge counterexample, the distance ceiling at 53 defects, [connectivity](../../phase80/broad/README.md) and [positive loss](../../phase80/connected/README.md) for every nearest word, the empty-face lower and transversal bounds, and the all-odd upper bound 682. Neither the independent minimum-loss-three computation nor any directional quota is needed. The density driver shares its code with [the peeling branch](../peel/judge.py).

## Reproduction

~~~sh
python3 -B audit.py
python3 -B verify.py
~~~

The first command independently checks the physical supports in [words.gz](words.gz), their defect count, minimum directional count, existence of an axis with one edit and the recorded split, positive loss, and the terminal block hashes. It does not regenerate the directory or rerun the density exclusions. The second command builds and runs both full sweeps in a temporary directory under Linux or WSL with C++20 g++ and Python 3.10+. Increase the density CPU cap with `--seconds` on a slower machine. No GPU is needed. With the earlier Lean module `Core75` compiled, run `lean -j1 OneSeven81.lean`.

The original geometry used 10.948 CPU seconds, and repeating it in a fresh directory used 14.825 CPU seconds with identical output. The density sweep used 234.306 CPU seconds and 232.362 wall seconds. Peak child RSS across the main runs was 166,220 KiB. The separate Python physical check used 0.80 CPU seconds. The receipts [geometry.json](geometry.json) and [checked.json](checked.json) include hashes and counts. The main computation and replay of geometry were run separately.

## Independent terminal evidence for one and zero vertical edits

~~~sh
python3 -B tail.py
python3 -B spins.py
python3 -B spins.py --flat
~~~

The first command reconstructs [the 16 index and deletion-mask pairs](tail.json) by rerunning the five nonempty depth-18 blocks with hash comparisons (35.60 CPU seconds). The second rebuilds each associated vertex-spin CNF and checks [its separate DRAT proof](proofs.json.gz) using gcc and the project's `proof/q6_recheck/drat-trim.c`. The third does the same for [the two words](flat-words.json) with roles (300266, 3716) and (434786, 9350) still present after depth 24 in the [zero-vertical sweep](../flat/field.json). To verify the link between the stored two words and the sorted full zero-vertical list, first run `python3 -B ../flat/geo.py DIR` with a fresh scratch directory, then use `python3 -B spins.py --flat --scratch DIR`. This link check was run on the primary geometry files and checks each file and block hash. The flat geometry was reviewed and the final two roles independently refuted. We did not independently regenerate the entire zero-vertical search in this supplement.

The [physical encoder](../../phase57/spins/physical.py) uses signs on vertices relative to the standard fully odd signing. Every all-odd source has such signs, since the difference across each edge from the standard signing sums to zero on each square and hence on every cycle. Flipping the 15 edges gives the target, with the role fixing their required states. All possibly full target squares are forbidden. The full and opposite-pair squares of the union, and the empty and opposite-pair squares of the target, are accounted for on the squares touching the repair. The degree charges on just the endpoints of edits and corners of possible empty target squares suffice. With counts $F,Z,O$ for full, empty and opposite-pair squares, the identity $F+Z-O=3|E|-2048+\sum_v(d_v-5)(d_v-6)/2$ follows by counting incident pairs of edges. The union contains the all-odd source and has zero empty squares. Dropping the remaining nonnegative charges preserves necessity. These terminal formulas use neither the field worker nor the transversal bound. The earlier filtering still depends on the stated native inputs.

Discovery used Glucose4 via PySAT and took 0.63 CPU seconds for the 16 roles and 0.08 seconds for the two others. Rechecking the archived proofs needs no SAT solver. Independent native checks took 2.30 and 1.05 CPU seconds including C compilation, the latter including reconstruction of the two indexed words. [The one-edit receipt](spins.json) and [the zero-edit receipt](flat-spins.json) lock the complete DIMACS and DRAT hashes. These 18 additional checks do not certify the full enumerations in Lean.

