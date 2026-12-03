# Two twelve-hole sides cannot share five holes

In a square-free graph on the eight-cube with directional counts 88 and seven 85s, call a missing edge of the 88-edge direction a hole. This note rules out two distinct light-coordinate sides with 12 holes each and five common holes. It makes no assumption on the parity syndrome or distance to an all-odd graph.

## Reduction to overlapping six-cubes

Let $A$ denote the intersection room, $X,Y$ its neighbors, and $D$ the opposite room. Regard each as two five-cubes joined by the heavy edges. The holes number $5,7,7,21$. Write $a,x,y,d$ for room edge totals in the five non-cut light directions. The [room bounds](../../phase69/quarter/README.md) are $101,107,107,112$. Their sum is 427, and $a+x+y+d=425$. In particular $x,y\ge105$.

Each chosen seven-face has at least 246 non-heavy edges because the opposite face has at most two lots of 132. If it has 248 or more, delete non-heavy edges down to 248. The [248 balance result](../../phase69/balance/README.md) prohibits a five–seven hole split. This leaves 246 or 247. One can use the new balance result for 247 and proceed directly to the equal-246 analysis. An alternative analysis below uses the earlier directional geometry for a **single** 247 spectrum.

In a room of size $x=106$ or 107, the 25 selected heavy edges bring the total to 131 or 132. Read the [complete six-cube catalogues](../../phase64/censuscheck/README.md) and mark each size-25 direction. There are respectively 482 and 4 marked roots. The seven-face $X+D$ opposite $A+Y$ has 263 or 264 non-heavy edges. Its two heavy layers are six-cubes of sizes 131 and 132 or both 132. In each layer a five-face is the given corresponding half of $X$. Extend each half to a labelled high six-cube, keeping the other half (in $D$) and all joins. The extension components are unordered edge sets in fixed physical coordinates.

For every high six-cube, try all six choices of the added axis and both choices of the base face. Try all permutations and translations of the five remaining coordinates, checking equality of the entire given half. The added-axis flip is included by the choice of base. This covers every placement of a high six-cube along that half. Independent choices of the two extensions permit the full range of relative placements. Interchanging the heavy layers of the initial root can be absorbed by relabeling the entire cube, so its ordering can be fixed here. Identical labelled extensions are stored once.

## Both chosen shores have 246 non-heavy edges

Then every extension layer has size 132. The independent program eliminates all 482 marked 131-edge rooms even before checking $D$. In a five-face, collect the multiset of unordered pairs of endpoint degrees over the edges of each direction. Sort the five multisets. This invariant is unchanged by isometries. In every marked 131-edge room at least one half has an invariant absent from **all** five-faces of all 132-edge cubes.

At least one of $x,y$ must therefore be 107. Set $x=107$ by interchange. There are 28 choices of the root and its two extensions with $d\ge110$, of which 24 have $d=110$ and four have $d=111$. In particular $d=112$ is impossible. This also excludes $y=105$ by the total 425, leaving $y=107$.

Form a second such triple on $Y+D$. To identify their common $D$ try every **simultaneous** five-bit signed permutation on both layers of the second triple, with or without a global heavy-bit flip. The two ordinary edge sets of $D$ must agree with the corresponding ones from the first triple. This uses $5!\,2^5\cdot2$ alignments and does not impose equality on independently normalized coordinates. The selection of heavy edges in $D$ remains free. There are 80 labelled alignments counting the root charts and isometries.

Each of the five ordinary counts required in $A$ is 85 minus its counts in $X,Y,D$. Every such count is at most $16+5=21$ by the doubled-slot bound. Also their sum is at most 101, leaving 67 alignments. Any four counts sum to at most 82. Indeed, split across the fifth direction and apply the [five-cube bounds](../../phase69/fivecuts/README.md) to the two halves. The maximal bounds for hole counts $0,\ldots,5$ are $32,36,40,42,44,44$. A split of five holes gives at most $40+42=82$. This leaves 41 labelled configurations, independently reconstructed as identical physical words.

## Where the eleventh heavy edge fails

At a five-bit address in $D$, exclude a heavy edge when both joins to $X$ and the heavy edge of $X$ are present. The same test applies with $Y$. These are two ordinary coordinate squares. In 40 configurations only ten addresses remain. In the last there are eleven, but two endpoints of an ordinary edge selected in **both** layers of $D$ are among them. Selecting all eleven again closes a square. Yet $D$ needs exactly eleven heavy edges.

[Opposite70.bound](Opposite70.lean) takes arbitrary physical selection bits for the heavy direction of $D$. Assuming the room is square-free and the two kinds of joining squares are absent, it proves at most ten edges on every one of the 41 rows. The result Opposite70.excludes rules out the eleven-edge completion. The [41 rows](patterns.txt) store the five required counts of $A$, the five axis words for each of the six layers $X_0,X_1,Y_0,Y_1,D_0,D_1$, and three words each for $X$ and $Y$ (heavy, join in layer 0, join in layer 1). Slots in an ordinary axis word are indexed by deleting the axis bit. The final six words use five-bit addresses.

## Alternative check allowing 247

With either $X$ or $Y$ as anchor, all possible totals in the independent layers are considered. The necessary lower bound on $d$ is 111 for a 131-edge anchor and 110 for a 132-edge anchor. The following counts include the two extensions at fixed labels of each marked anchor.

| Total in anchor | Non-heavy edges across anchor and $D$ | $d$ | Combinations |
|---:|---:|---:|---:|
| 131 | 263 | 111 | 468 |
| 132 | 263 | 110 | 1,626 |
| 132 | 263 | 111 | 192 |
| 132 | 264 | 110 | 24 |
| 132 | 264 | 111 | 4 |

At least one anchor has size 131 or more. The absence of $d=112$ now forces at least one 132-edge anchor and the other of size at least 131. Normalize the first to $X$. Apply the same common-room and count tests. On the allowed positions of $D$ subtract the size of a matching of ordinary edges present in both layers. At least one endpoint of each such edge must be omitted. The algorithm uses bipartite augmenting paths. The bound requires only that the reported matching be valid.

There are 376 remaining alignments. Every one has $x=107,y=106,d=111,a=101$ and $Y+D$ contains 263 non-heavy edges. Thus the joins on $A+X$ number $247-101-107=39$. The other five counts there are $40,41,42,42,43$ in sorted order. This spectrum alone is feasible. However, [the earlier paired quota test](../../phase69/middle/README.md) leaves 355 labelled rows for this spectrum, and on every row the unique 39-edge direction divides the twelve holes six plus six. The required split is five plus seven. This rules out all 376 at the geometric stage, without consulting any 247-edge SAT certificates.

## Reproduction and proof boundaries

~~~sh
python3 -B independent.py
python3 -B replay.py --full
~~~

The first command is standard-library Python and verifies the 246-only proof using endpoint sets. The second needs Linux/WSL, Python 3.10+, GCC and an x86-64 host supporting the earlier BMI2 enumeration. It recompiles the word-based overlap search, compares the 41 rows with the independent endpoint implementation and reruns both earlier rank and paired-quota sieves at minimum 39. Omit --full to read the stored quota results instead of regenerating them. The [full receipt](receipt.json) records source hashes, intermediate counts, 7.476 CPU seconds, 9.872 seconds elapsed and a peak child RSS of 281,576 KiB.

To compile the terminal, place Quarter69.lean with graphs.edges from phase69/quarter and Opposite70.lean with patterns.txt in an empty directory using Lean 4.19.0, then run

~~~sh
lean -j 1 -o Quarter69.olean Quarter69.lean
LEAN_PATH=. lean -j 1 Opposite70.lean
~~~

The printed terminal axioms are propext, Lean.ofReduceBool and Quot.sound. The catalogue enumeration, coverage by isometries, filtering down to the 41 rows, and the alternative 247 check are outside this Lean module. The cold integer replay reads earlier complete catalogues without regenerating those catalogues. It does not solve the unrestricted 683-edge problem.
