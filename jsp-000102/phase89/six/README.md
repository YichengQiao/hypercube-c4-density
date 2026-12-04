# A restriction on 680-edge all-odd sources

**Computer-assisted proposition.** If a four-cycle-free 683-edge graph $G$ of the eight-cube differs in 15 edges from an all-odd 680-edge graph $H$, then $G$ has **at most 63 even squares**. No condition on the directional profile or the isometry type of the source is needed. The [earlier distance lower bound](../../phase77/prior/39.md) for 683-edge graphs is an input. The [global even-square bound of 57](../../phase84/README.md) then leaves 57, 59, 61 and 63 in this branch. We do not resolve those four values or general existence.

## Price and blocker counts

As in [the 682-edge source argument](../optimal/README.md), let $M=H\setminus G$, $A=G\setminus H$, $U=G\cup H$. Here their sizes are 6, 9 and 689. Write $F$ and $O$ for the numbers of full and opposite-only union squares, $D$ for the number of even target squares, $Q$ for the sum of $q(d)=(d-5)(d-6)/2$ over union degrees. Since each square of $H$ contains one or three edges, the union has no empty squares. Counting corners as in the cited argument gives
$$F=19+Q+O,\qquad
C=(105-D)/2 = \sum_s\lfloor(|M\cap s|+|A\cap s|)/2\rfloor.$$
Every full square consumes at least one cancellation and meets both roles. Thus $D\le67$ and $D$ is odd. We investigate $C=19,20$. The source degree charge is $2048-3\cdot680=8$, divided equally between the parity classes by the equal degree and corner sums. Each deletion is the sole deletion on at least two full squares. Otherwise restoring it and undoing one addition gives a closer free graph of size 683.

For $e=xy\in A$, its **original blockers** are the squares with the other three edges in $H$. Each blocker requires a deletion. On a transverse square with both source arms present the opposite edge is present, by oddness. Write $n_e$ for the number of directions in which both arms are absent. Then
$$b_e=d_H(x)+d_H(y)-7+n_e$$
is the number of original blockers. On each of the $n_e$ squares the sole source edge is opposite $e$. Such a square counts toward $O$ if no other edge is added. The number $k_e$ of distinct squares through $e$ meeting any deletion can exceed $b_e$. We count **squares**, including a square with several deletions just once.

## The deletion-pair bound

Choose one deletion to pay each original blocker. Two different squares through an addition have no other common edge, so their assigned payers differ. Each addition creates $\binom{b_e}2$ unordered pairs of assigned deletions. The same pair can occur at distinct additions. Bound this multiplicity using the geometry of the two deletion slots. Distance in this table means minimum Hamming distance between their endpoints.

| Slots | Potential common additions via two different squares | Capacity with additions pairwise noncofacial | Capacity with at most one square carrying several additions |
|---|---:|---:|---:|
| Parallel, distance 2 | 2 | 1 | 1 |
| Perpendicular, distance 0 | 6 | 1 | 2 |
| Perpendicular, distance 1 | 3 | 2 | 2 |
| Any other distinct pair | 0 | 0 | 0 |

For parallel slots the two intermediate translates together would force all four source edges on a transverse square, impossible. For incident slots the possible additions meet their common endpoint, and three of them occupy three different pair squares. For perpendicular slots at distance one the three candidates are the connector between the nearest endpoints and two parallel translates. Taking all three creates at least two different pair squares. [`pairs.py`](pairs.py) also checks the table physically. Fix one slot by symmetry, test each of the other 1,023 slots, enumerate every subset exceeding the claimed capacity by one, and inspect the forced source edges and addition pairs.

Let $W$ sum the capacities over the 15 deletion pairs. Then $W\ge\sum_e\binom{b_e}2\ge2\sum_e b_e-27$. Removing a deletion of least incident capacity $u$ leaves $W-u$, where $6u\le2W$. For totals 18, 19 and 20 the respective necessary thresholds on $(W,W-u)$ are $(9,6),(11,8),(13,9)$. [`PairPay89.thresholds` and `PairPay89.triple`](PairPay89.lean) prove the arithmetic from the capacity and least-incidence premises.

## Physical generation

[`catalogue.cpp`](catalogue.cpp), copied from phase 38, regenerates 1,368,944 five-edge representatives. View the edges as five rows of eight ternary symbols with one variable coordinate per row. The nonempty groups of variable positions partition the rows. Generate all such partitions and fixed bits on their columns, identifying complements on each column. Sorting and permuting rows reduces the variable-containing columns to representatives. Complete them by every sorted multiset of constant columns up to the remaining row stabilizer. Discard repeated edges. These are translations, row permutations and coordinate permutations only. No connectedness test is required. Apply the five-slot capacity threshold, try every remaining cube slot, and retain it if its incident capacity is minimal and the six-slot bound holds.

For fixed deletions compute $k_e$ for each other slot. Select the additions with $k_e\ge2$ first. Their **gain** is $\sum_{k_e\ge2}(k_e-1)=\sum_e k_e-9+\#\{e:k_e=0\}$. Enumerate subsets with that gain, then fill all remaining one-hit and possible zero-hit slots. At most $6\cdot7\cdot3=126$ incidences with non-deletions are possible, so at most 63 multi-hit candidates need bit positions. Throughout, source bits are constrained by a vertex potential and a fixed odd reference. Pins incompatible with these parity equations are rejected. We bound source degrees and the signed neighbor sum using [`Signed88.field`](../../phase88/Signed88.lean). If $B$ assigns sign $+1$ to source edges and $-1$ to other cube edges, $B^2=8I$ by oddness, so $B(d_H-5)=12-2d_H$ pointwise.

### Case split

For $D=67$ we have $F=C=19$, $Q=O=0$. For $D=65$ we have either $F=20$ or $F=19$. In the latter case $Q=O=0$ and only one cancellation beyond the 19 full squares is available. A square containing multiple additions must use this extra unit, since a full such square has three additions and one deletion. Two distinct nonfull squares each meeting both roles likewise require two extra units.

1. **Base case.** Union degrees are 5 or 6, $O=0$, additions pairwise noncofacial and every square meeting both roles full. This covers $D=67$ and some $D=65$. [`inspect.hpp`](inspect.hpp) permits arbitrary surplus cancellations due solely to deletion multiplicities. Thus its conclusion also applies to this case at any other $D$. Here $n_e=0$, $k_e=b_e$ is 1, 2 or 3, $\sum b_e=19$, and the gain is 10. On a blocker pin its three source edges. On every other transverse square pin the opposite parallel edge absent. Addition endpoints have degrees in $\{4,5\}$ summing to $7+b_e$. Compute $C$ by adding to 19 a unit for each deletion-only square with at least two deletions or each full square with three deletions. An all-odd source cannot contain four deletions on a square.
2. **Twenty full squares.** Now $F=C=20$ and $Q+O=1$. Additions are pairwise noncofacial and all mixed squares are full. Thus $k_e=b_e$ and $\sum b_e=20$. If $O=1$, exactly one non-blocker translate is present, so $\sum n_e=1$. If $Q=1$, exactly one union vertex has degree 4 or 7. At most one edge can have $b_e=4$ and at most one can have $b_e=0$. A zero requires adjacent source degrees 3 and 4, uses the exceptional union charge, and rules out a four. The gain is 11 or 12. [`twenty.py`](twenty.py) explicitly tries all physical zero-hit positions when needed. [`one.inc`](one.inc) extends the ordinary degree intervals by one while the exception is unknown. Even if both endpoints of one addition need a wider interval, at most one lies in a given neighborhood by bipartition. Thus one unit of flexibility also suffices in the signed neighbor sum. If a four is known, the exception is reserved there. If a present non-blocker translate is known, it uses the entire allowance. In the terminal [`field20.py`](field20.py) we try none or one of the $9\cdot7-20=43$ non-blocker translates present and use the endpoint degree equality. Endpoint charges can be summed over additions because their endpoints are disjoint.
3. **One missed blocker.** For $F=19$ with pairwise noncofacial additions, if a mixed square is nonfull, it is unique. Its sole source edge is the deleted lateral arm. Otherwise it would be an opposite-only union square. All $n_e=0$ and $1\le b_e\le3$. One $k_e=b_e+1$, all others equal $b_e$. The gain is 11. [`miss.py`](miss.py) tries each possible exceptional square on a multi-hit edge, using actual blockers for the degree and private-square tests.
4. **One square with cofacial additions.** Here $F=19$, and a unique square $P$ has two or three additions. Its only source edge may be deleted and must be deleted for a triple. Away from $P$ all mixed squares are full singleton blockers. The blocker total is 19 for a pair, 18 for a triple. The relaxed capacity column applies. The maximum union degree is 6, and the minimum 5. Off $P$ every addition endpoint has source degree 4 or 5. An endpoint shared by two additions has degree 3 or 4. Only the addition opposite the unique source edge of $P$, if included, has $n_e=1$.
   
   If $P$ meets a deletion then $\sum k_e=21$ for a pair or triple. Every addition has a hit, so the gain is 12. If $P$ meets no deletion, it carries a pair, $\sum k_e=19$, and the gain is 10 or 11. An opposite pair has no zero-hit member. In an incident pair, one member has $n_e=1$ and therefore at least one blocker. Thus a possible zero-hit member is unique and belongs to $P$. In all cases $k_e\le4$, with at most two fours, both on $P$. For a triple the middle edge has two shared endpoints and $n_e=1$, while each outer edge has one shared endpoint and $n_e=0$. Each then has $b_e\le2$.

   [`exception.inc`](exception.inc) permits at most one cofacial square in the multi-hit subset. If two of its members determine $P$, use that square. Otherwise try every square through each member in turn, and every square through a one-hit candidate if none of the multi-hit members belongs to $P$. This exhausts even the case with a zero-hit member. Complete $P$ by the subsets of other positions with fewer than two hits, and try each legal position of the unique source edge. Count the addition multiplicity at each endpoint before bounding source degrees. All later additions have disjoint endpoints outside the fixed additions.

### Endpoints

Each output row contains $D$, six deletions and nine additions. Each slot is eight times its lower endpoint plus its axis number. For the last three branches [`canon.cpp`](canon.cpp) chooses a translation and coordinate permutation from the role counts. It compares **complete** transformed edge lists sorted separately by role. Unresolved ties may retain redundant rows. No hash or incomplete invariant can merge geometrically different words.

The terminal is [the physical propagation checker](../optimal/field.cpp) with deletion mask 63. It reconstructs $D$ from the actual squares, enumerates choices of full squares paying the deletions, uses both source shore charges of four and the union and target corner identities, and branches on unresolved source bits. Bounded attempts retain every unresolved case for deeper checks. Ten $D=67$ cases after depth eight also have independent DRAT certificates. [`cnf.py`](cnf.py) encodes their actual source spins, roles, forced translates and degree intervals. It uses the opposite choice of signed coordinate reference from the C++ checker. Both references are odd on each square.

## Replay

| Branch | Physical rows | After role-preserving reduction | After depth zero | Next depths and survivors |
|---|---:|---:|---:|---|
| Base, $D=67$ | 487,941 | 487,941 | 1,068 | 8 → 10, 24 → 0 |
| Base, $D<67$ | 80,387 | 80,387 | 0 | — |
| Twenty full | 207,982 | 14,902 | 4,413 | 8 → 42, 26 → 0 |
| Missed blocker | 40,097 | 4,853 | 1,646 | 24 → 1, 48 → 0 |
| Cofacial | 1,087,268 | 159,540 | 275 | 8 → 0 |

Base rows below 67 split into 30 at 61, 1,617 at 63 and 78,740 at 65. All counts refer to potentially repeated rows. [`verified.json`](verified.json) gives uncompressed SHA-256 values and measurements per stage.

Run the commands below in this directory under Linux or WSL with Python 3.10+, GCC, C++20 g++ and Lean 4.19.0.

~~~sh
python3 -B replay.py
lean PairPay89.lean
~~~

Optionally append `--emit DIRECTORY` to store the five full terminal streams. The checker needs `../optimal/frame.hpp`, `../optimal/field.cpp`, `../../phase88/zero/model.py` and `../../../proof/q6_recheck/drat-trim.c`. No old five-edge archive is needed. The complete replay includes `python3 -B test.py` for all ten certificates (59,639 compressed bytes). Optional rediscovery using python-sat 1.9.dev25 and Glucose4 in a disposable copy uses `python3 -B test.py INDEX 10` for index 0 to 9, requesting a ten-second interrupt and replacing the proof on success.

The complete cold build and replay took 121.54 CPU seconds with a peak child RSS of 253,148 KiB. All five regenerated streams matched the discovery runs byte for byte. Producing and first verifying the ten supplementary certificates took 7.05 CPU seconds separately. An earlier, weaker propagation at twenty full squares used two interrupted explorations totaling about 38 CPU seconds. Neither incomplete run is evidence for the conclusion.

The two Lean theorems use only standard axioms and check the arithmetic of the deletion-pair bound. The physical geometry, enumeration and conclusions are computer-assisted, without an end-to-end Lean theorem here.
