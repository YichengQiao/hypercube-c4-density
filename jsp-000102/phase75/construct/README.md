# Folding a pair of seven-cube shores

The maximum over all pairs of odd shores and arbitrary crossing choices is 682. More generally the same upper bound holds if in one cut neither shore has an empty square or a square with just two incident edges. No input seed or assumption of isometry between the shores is needed. The [Minamoto witness](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json) attains the bound. [Small repairs](SMALL-REPAIRS.md) gives additional necessary conditions on every cut of every prospective 683-edge graph. These results leave the general existence question open.

## The involution

Let $E$ be the size of any edge set, $t=3E-2048$, $q(d)=(d-5)(d-6)/2$ and $Q=\sum_v q(d_v)$. The charge is nonnegative on integers. Use $Z,O,Y,F$ for the numbers of empty, opposite-pair, adjacent-pair and full squares. Counting incident selected pairs at vertices gives
$$Q=-t+Z-O+F.$$
Indeed on each square the number of incident pairs minus its number of edges plus one is $1,-1,0,1$ in these four cases and zero on odd squares. Each edge lies in seven squares.

Fix an axis $i$. Write $h,v$ on counts for horizontal and vertical squares, respectively omitting and using $i$. Write $T,U$ for the positions with and without an $i$-edge, and $O_T,O_U$ for vertical opposite pairs with only the crossings selected or only the horizontal edges selected. In both shores, toggle the edge at a horizontal slot exactly when its endpoints have the same crossing status. This is a vertex switch with bits given by the XOR of the crossing status and the parity of the seven horizontal coordinates. It preserves every square parity and is its own inverse. Write primes for the result, which may contain full squares.

On vertical squares the involution swaps $Z_v$ with $O_U$, and $O_T$ with $F_v$. It preserves the edge counts of all remaining vertical squares. Thus $E'-E=2(Z_v+O_T-O_U-F_v)$. In the wedge formula for $Q'$ replace $Z'_h+F'_h$ by $Z_h+O_h+Y_h+F_h-O'_h-Y'_h$, substitute the vertical changes, then eliminate $Z_v-O_U$ with the original wedge formula. This gives
$$Q'_i+2O'_{h,i}+Y'_{h,i}=-8t-7Q-12O_T+12F_v+8Z_h+8F_h-6O_h+Y_h.$$
In particular a square-free graph satisfies
$$24E+7Q+Q'_i+6O_h+12O_T\le16384+8Z_h+Y_h.$$
The maximum above follows immediately. Each square is horizontal in six cuts. An opposite pair contributes to $O_T$ in just one cut. Summing and using the original wedge formula gives
$$\sum_i (Q'_i+2O'_{h,i}+Y'_{h,i})=6Y-8t-8(Z-O)+16F.$$
Consequently $3Y\ge4(Q+2)$ at size 683 with no full square.

## Signs and degree correlations

Give a selected edge sign $+1$ and an absent one sign $-1$. On each even square give each diagonal the product along either two-step path joining its endpoints. Negative diagonals number two for O, one for Y, and zero otherwise. On a horizontal square the fold reverses a diagonal sign just when the endpoints have different crossing statuses. Let $M_-$ and $M_+$ be the sums over negative and positive diagonals of even squares, respectively, of the Hamming distance between those endpoints' six transverse selection vectors. Summing the changes in the numbers of negative diagonals gives
$$M_- - M_+=8t+8Z+4O-16F+\sum_i Q'_i.$$
The diagonal statistic is also a sum over coordinate three-cubes. Each square with one specified transverse axis belongs to one such cube. The local distribution in [verify.json](verify.json) lists the signed contribution to $M_+-M_-$, then counts of Z, O, Y, one-edge and three-edge faces, then multiplicity.

At vertex $x$ let $g_j(x)$ be the selection bit for axis $j$, and $L_{ij}(x)$ the indicator of even parity on the $ij$ square through $x$. In the fold along $i$, at the translated vertex $x\oplus e_i$ the $j$ bit for $j\ne i$ equals $g_j(x)\oplus L_{ij}(x)$. Put $c_{ij}(x)=L_{ij}(x)(1-2g_j(x))$ and
$$X=\sum_{i,x}\sum_{j<k,\ j,k\ne i}c_{ij}(x)c_{ik}(x).$$
This counts each pair of even squares sharing an edge once at each endpoint. Its contribution is $-2,0$ or $2$. Expanding the quadratic gives $\sum_i Q'_i=8Q+X+$ the sum of individual bit-change costs. A positive change costs $d-5$ and a negative one $6-d$. Summing both axes over all corners gives $2(\sum d-20)$ on Z, $4$ on O, $4+2(d_z-d_x)$ on Y and $2(24-\sum d)$ on F. Use cyclic order $x,y,z,w$, starting at the corner with both edges on Y.

On negative diagonals the two endpoints have a total of two selected square arms. Their transverse distance is at most $14$ minus their degree sum, by counting absent transverse arms. On positive diagonals the two within-square degrees agree, so distance is at least the absolute degree difference. Substitution for square-free graphs gives
$$
\begin{aligned}
8(t+Q+Z)+X\ \le\;&
\sum_Y(10+d_x-3d_z-|d_y-d_w|)\\
&+\sum_O(20-\sum d)\\
&+\sum_Z(2(20-\sum d)-|d_x-d_z|-|d_y-d_w|).
\end{aligned}
$$
If all degrees are five or six, the right side is at most the number $B$ of Y squares with $d_x=6,d_z=5$. At size 683 this forces $X\le B-8-8Z\le D-10Z-7$, where $D=Z+Y+O$ and $O=Z-1$. Thus if $D<10Z+7$ some two even squares sharing an edge have opposite transverse statuses at both endpoints. No universality of the degree assumption is asserted.

## Replaying

From this directory use Python 3.10+ and Lean 4.19.0.

~~~sh
python3 -B verify.py
python3 -B arms.py
python3 -B check_proofs.py
lean Arm75.lean
~~~

The Python checks use the standard library and the two external project paths listed in [release.txt](release.txt). The controls are two square-free 682-edge graphs, an invalid 683-edge graph with five full squares, empty and complete graphs and three random graphs. All 64 folds are checked by actual edge sets. The three-cube table tests all 4096 inputs, retaining 2902. These finite checks test the identities on controls. The general proof above is algebraic.

The independent arm enumeration and the optional two SAT refutations test the last parallel-edge case of the small-repair argument. The latter use 1920 variables and 69748 clauses per instance. The Python verifier regenerates the clauses and checks reverse unit propagation while retaining deleted clauses. Discovery used Glucose4 via python-sat and took about 0.11 CPU seconds for both instances. Verification took 0.52 CPU seconds and the fold controls 0.17 CPU seconds in the recorded runs. See [pilot.json](pilot.json), [proofs.json](proofs.json), [arms.json](arms.json) and [verify.json](verify.json). Local Lean compilation took about 1.5 seconds wall time. The Lean theorem here proves the five-arm contradiction from stated bit and count constraints. The geometric reduction to these constraints, the degree correlation inequality and the small-syndrome argument are paper proofs. No unrestricted SAT refutation is supplied.
