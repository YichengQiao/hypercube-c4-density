# Radius at 57 even squares

For every square-free graph $G$ on the eight-cube with 683 selected edges and 57 even-occupancy coordinate squares, the minimum number $\tau$ of toggles to achieve odd occupancy on every square is at most **17**. This native result uses the cube edge-isoperimetric inequality. It uses no particular direction counts, no assumption about the distance or defect count of other graphs, and no empty-square transversal bound. The independent earlier distance floor 15 leaves only 15 and 17.

## Geometry and ordinary prices

Assume $\tau\ge19$. It is odd by counting square incidences. Use the [phase 82 slicing and inverse-rotation argument](../../phase82/radius/README.md), substituting 57 for 55. The least crossing count $v$ is odd and at most 13 since the eight counts sum to 114. For $v=13$, the necessary overlap at threshold 19 is still at least three, so the three-anchor mode applies to **every** pivot. The shapes on six sites with boundary at most 30 use the [phase 82 extension](../../phase82/mid/README.md).

There are 186 arithmetic rows. The two empty shortest-word censuses $(d,l)=(28,11),(30,12)$ used in forming these rows are rerun. One case avoids a larger shore list. At $v=13$, smaller defect count 12, smaller-layer minimum 3, larger-layer minimum 16, the smaller word $A$ and the crossing projection $P$ give a larger-layer repair $A\triangle P$ of length at most 16. Since 16 is minimum, that word itself occurs in the shortest-word census. Taking it and the empty shore covers the same defects. Thus the four nonempty-shore rows at these parameters are redundant. All remaining length-14 and length-15 seeds with 32 defects are absent.

| Minimum crossing | Chart length 19 | Chart length 21 | Distinct classes represented by 19 | Additional classes represented by 21 |
|---:|---:|---:|---:|---:|
| 1 | 199 | 14 | 102 | 5 |
| 3 | 987 | 36 | 676 | 7 |
| 5 | 1,272 | 0 | 572 | 0 |
| 7 | 15 | 0 | 7 | 0 |
| 9 | 1 | 0 | 1 | 0 |
| 11, 13 | 0 | 0 | 0 | 0 |

The algorithm retains the shortest available representative for each exact 57-square orbit. This does not assert that the exhibited length is the minimum. In particular the geometry calculation alone gives $\tau\le21$ for any labelling with 57 even squares.

Write $Z,O$ for empty and opposite-only squares. The wedge identity for a square-free graph is

$$ Z-O-\sum_x q(d_G(x))=3|G|-2048,\qquad q(n)=(n-5)(n-6)/2. $$

The right side is one. The [phase 82 degree-price algorithm](../../phase82/radius/README.md) with its [faster implementation](../../phase82/mid/README.md) excludes 1,369 of 1,370 classes. Odd squares have zero weight. The penalty $-58$ for a full square suffices since at most 57 squares can contribute positive weight. The 16-bit signed tables fit since the sum of absolute bounds on all score terms is at most $57\cdot58+256\cdot15$, and the difference of two such bounds also fits. Every plan is checked to finish strictly below its node limit with no feasible leaf. Unsuccessful search plans confer no exclusions.

## The parallel-edge class

Index 678 requires a separate proof. Its toggles are the 16 direction-7 edges over $0,\ldots,15$ and the three direction-$4,5,6$ edges at 143. Arrange two base four-cubes on axes $0,1,2,3$, with the three middle coordinates zero and the last bit zero or one. The replay checks directly on all 1,792 squares that the defects are precisely:

* 45 squares using an axis $j\in\{4,5,6\}$ and direction 7 at base sites $0,\ldots,14$,
* 12 squares in the upper layer through vertex 143 using one middle and one base direction.

For an even square let its known edge bits be $a,b,c$, with $b,c$ opposite. Its last bit is $a\oplus b\oplus c$. Define the reward by $+1$ for empty, $-1$ for opposite-only, $0$ for adjacent-only, and $-1000$ for full. This is the entire local truth table in `parallel.cpp`.

Both base four-cubes are all-odd. Each is the prefix-parity reference plus the edge gradient of a Boolean potential on its 16 vertices. Fix both potentials $a_x,b_x$ at site 15 to zero. On a square in a base direction and direction 7, oddness forces the joining bit

$$ h_x = h_{15}\oplus a_x\oplus b_x\oplus (|x|\bmod2). $$

Here $|x|$ is the Hamming weight. The code enumerates the low base graph up to permutations of its four axes, leaving 1,408 cases. These permutations fix the exceptional site and preserve the displayed defect support. For each bottom graph, try all 32,768 top graphs and both choices of $h_{15}$. All middle directions remain interchangeable, so we may set the first $B$ upper middle arms at site 15 to one, where $0\le B\le3$.

At each site $x<15$, let $c,d$ denote bottom and top internal degrees. Try all pairs of three-bit words $X,Y$ for the bottom and top middle arms. Subtract the two actual charges $q(c+h_x+|X|)$ and $q(d+h_x+|Y|)$. Add the three rewards with bits $(h_x,X_j,Y_j)$. If $x=15\oplus2^i$, also add the three upper rewards with known bits $(t,\mathbf{1}_{j-4<B},Y_j)$ where $t$ is the upper internal edge joining $x$ to site 15. Take the largest local score. At 15 itself charge the known upper degree and the minimum bottom charge over its three free middle arms. This counts all 57 rewards and exactly 32 degree terms. Ignoring the other nonnegative degree charges and independently maximizing gives an upper bound. The maximum over every base configuration is **zero**, strictly below one.

## Replay

Run `python3 -B replay.py` with Linux/WSL, Python 3.10+, GCC C++20 and x86-64 BMI2/POPCNT. Keep the phase 82 radius and mid release trees in their original locations. The default rebuilds the geometry, checks the absolute locations of the 57 exceptional squares, replays the two-base calculation and reruns all successful factor-elimination plans. `--prices-only` takes the geometry ledger as input. No SAT solver, GPU or network is needed. The calculation and coverage argument have no Lean translation here.
