# Pairwise lower bounds on the number of horizontal edits

Let $G$ be any square-free graph of exactly 683 edges in $Q_8$. For each axis $i$ let $d_i$ be the minimum number of **total edge toggles** needed to make every square on its two horizontal shores odd, with the crossings unchanged. Let $\tau$ be the minimum number to make every square of the full cube odd. For two distinct axes $i,j$, let $b$ be the number of the other six directions whose edge counts in $G$ are odd, and put $m=\min(b,6-b)$.

**Proposition.**
$$d_i+d_j\ \ge\ \min\{27,\tau+\min(2,m)\}.$$
By [phase 39, Theorem 1](../prior/39.md), $\tau\ge15$ for any such graph. Applying that result gives the following bounds.

| Parities of the six remaining direction counts | Minimum sum |
|---|---:|
| All the same | 15 |
| One direction differs from the other five | 16 |
| At least two of each parity | 17 |

In particular axes with counts of the same parity require a sum of at least 16, since the total is odd, making $b$ odd. In profile $(88,85^7)$ the light-light bound is 16 and the heavy-light bound is 15. If a pair attains 15 then $\tau=15$ and neither horizontal repair realizing the minima edits any of the six remaining directions.

## Proof

Take minimizing repairs, and write $L=d_i+d_j$. If $L\ge27$ there is nothing to show. Call the six remaining directions common. Denote the two numbers of edits in common directions by $x\ge y$, reversing the labels if necessary. Each repair produces four all-odd six-cubes on these directions. For any pair of directions in a six-cube, their two counts sum to an even number, since their edges partition into sixteen odd squares. Thus the six counts have one common parity in each six-cube, hence also after summing over the four cubes. Attaining either common parity requires at least $m$ edits in the common directions. So $y\ge m$.

On the common directions the symmetric difference of the two edit sets is a union of four cuts, of total size $\Delta\le x+y\le L$. Use the smaller shore in each cube to specify these cuts, and let $\ell$ be their total vertex count. As in [Stitching](GLUE.md), a cut with smaller shore size $s$ has boundary at least $s(6-\log_2 s)$. For $12\le s\le32$ this exceeds 26 by concavity and the endpoint values. For $1\le s\le12$ we similarly have $s(4-\log_2 s)\ge4$ (use $12^3<2^{11}$ at the upper endpoint). Consequently either $\ell=0$ or $\Delta\ge2\ell+4$. In particular $x\ge\ell$ and, if $\ell>0$, $x\ge\ell+2$.

Apply [the same star toggles and stitching construction](GLUE.md) to the repair with $x$ common edits. The result agrees with the other repair on the common directions. Its total edit count relative to $G$ is at most $L-x+\ell$. All its squares are odd except possibly those of the pair $i,j$, which have uniform parity. The number of parity changes on this pair is at most $L-x-y+\ell$, since **neither** list of common edits affects these squares.

For an odd six-cube with $e$ edges and $w$ three-edge squares, $5e=240+2w$. Thus $e$ is even. The wedge identity in [Stitching](GLUE.md) gives $3e\le400$, hence $e\le132$. Counting the common directions in the repair with $y$ common edits, we see that $G$ had at most $528+y$ edges in those directions. Its two distinguished directions therefore have at least $155-y$ edges, giving at most $37+y$ even squares of this pair. After stitching the number of even squares of this pair is at most
$$37+y+(L-x-y+\ell)\le 37+26<64.$$
Uniform even parity is impossible. The resulting graph is all-odd, so $\tau\le L-x+\ell$. If $\ell=0$ we save $x\ge m$ edits. Otherwise we save at least two. This proves the proposition and the equality claim.

## Scope and replay

`PairEdit77.numeric` formalizes the displayed proposition as an arithmetic consequence of the explicit hypotheses in `PairEdit77.Stitch`. `PairEdit77.six` verifies the six-cube bound given its two physical counts. `PairEdit77.pair`, `PairEdit77.sameParity`, `PairEdit77.lightA` and `PairEdit77.equality` apply the explicit premise $\tau\ge15$. The geometry, the derivation of the counting inputs and the earlier obstruction at distances below 15 are outside this module. The earlier result combines structural arguments, finite enumerations and checked certificates. The supplied phase 39 text is a reference, with no claim of a fresh replay of those archives. The stronger lower bound of 17 in the table concerns a **pair sum**, without asserting a full-odd distance of 17.

Run `lean PairEdit77.lean` with Lean 4.19.0. Only `Std` is imported. [Receipt](pair.json) records the source hash, axiom report and 1.703 CPU seconds for local compilation.
