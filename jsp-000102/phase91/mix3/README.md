# Three deletions and one insertion are impossible

Let $G$ be any square-free edge set of the eight-cube with at least 683
edges. Choose any coordinate as vertical. Keep its edges, and require
odd occupancy on every square in each horizontal seven-cube. No such
repair $R$ can delete three edges of $G$ and insert one new edge.
Together with [Pure91.roles](../Pure91.lean), this gives a floor of
**five changed edges** for each cut. The mixed-case proof below uses
native computation. It has no density, directional profile,
full-cube distance, or defect-count premise.

## Prices

Let $T(x)$ indicate a selected vertical edge at seven-bit address $x$.
A horizontal slot is called TT if both endpoints have $T=1$.
Let $Y$ count TT deletions and let $u=1$ if the insertion is outside
TT slots, zero otherwise. Write $q(d)=(d-5)(d-6)/2$ and $Q$
for its sum over the degrees of $R$, including the crossing bit.
The fold toggles horizontal slots with equal crossing bits. Its
charge is $Q'$. The paired parity sectors of each shore
(original charge on one parity plus folded charge on the other)
have the same total, of the form $1+3b$ with nonnegative integer $b$.
In particular $Q+Q'=4+6p$ where $p$ sums the two shore parameters.
See [Sectors76.identity](../../phase76/next/Sectors76.lean).

Let $f,o$ count TT slots with both or neither horizontal bits set
in $R$. By [Balance75.identity](../../phase75/Balance75.lean),
$$24|R|+7Q+Q'+12o=16384+12f.$$
Indeed the two horizontal terms vanish on both shore graphs and
their folds by oddness. Each physical square is counted eight times
in the ordered, rooted face sums. Since $|R|=|G|-2\ge681$,
$Q+p$ is even and $Q+p+2Y+2u\le8$.
Here $f-o$ is the sum over TT slots of the two repaired bits minus
one. The original bits sum to at most one, so $f-o\le1-u-Y$,
with equality only when every TT slot has exactly one original bit.
Equality in the numerical budget implies this slotwise equality.

Put $U=G\cup R$. Let $F$ and $O$ count full and opposite-only
horizontal squares in $U$. The [union bound](../Mix91.lean) reads
$$9+Q_U+O\le Q+Y+F.$$
For a direct derivation, $q(d)=\binom d2-5d+15$. The horizontal
wedge count of an odd square equals its edge count minus one.
After restoring three edges it still has this value, with an
additional one if full and a loss of one if opposite-only. Thus
the horizontal wedge count increases by $18+F-O$. The mixed wedges
increase by at most $3+Y$. The total degree increases by six.

Every full square uses the lone insertion, since $G$ is square-free,
and at least one deletion, since $R$ has odd shores. Distinct squares
through the insertion share no other edge. Hence $F\le3$. The integer
budgets give exactly the following possibilities.

| $F$ | $Q$ | $Y$ | $p$ | $u$ |
|---:|---:|---:|---:|---:|
|2|7|0|1|0|
|3|4|2|0|0|
|3|5|1|1|0|
|3|6|0|2|0|
|3|7|0|1|0|

All attain the numerical budget. In every case $Q_U\le1$. Hence
every degree in $U$ belongs to $4,\ldots,7$.

## Placement coverage

Each full square contains an odd number of deletions. With at least
two full squares and only three deletions there is exactly one
deletion per full square. For a deleted edge $xy$, let $b_e$ count
squares in its shore with all three other bits present in $R$.
Each such square is full in $U$. Thus $b_e=1$ for a deletion
on a full square, and zero otherwise. In the six transverse
directions count pairs of arms at $x,y$. Oddness forces the
opposite edge to be present when both arms are present. If $n_e$
counts directions with neither arm then
$$n_e=6+b_e+T(x)+T(y)-d_R(x)-d_R(y)\ge0.$$

For $F=2$, the third deletion has $b_e=0$, $Y=0$ and $Q_U=0$.
If it meets neither of the first two deletions, both endpoints
have $d_R\ge4$. This contradicts $d_R(x)+d_R(y)\le7$.
Consequently **all edits are in one shore** in both branches.

Take the insertion to be $(0,1)$ by a horizontal isometry.
The full squares use the next $F$ axes, of weights $2,4$ and
possibly $8$. For each such weight $i$ the deletion is one of
$L=(0,i)$, $R=(1,1+i)$ or $P=(i,1+i)$. Reorder the weights
and exchange the insertion endpoints. For $F=2$ this leaves
$PP,LP,LL,LR$. For $F=3$ it leaves
$PPP,LPP,LRP,LLP,LLR,LLL$. In the two-square case, try every
edge meeting the first two deletions outside the two full squares.
An unused direction can be taken to have weight 8 by permutation.
These reductions impose no symmetry on the crossing set or the
remaining physical edges. The independent geometric control expands
the representatives to all 2,400 and 540 labelled configurations.

[shapes.py](shapes.py) assigns crossing bits and $U$ degrees
to the insertion and deletion endpoints. At insertion endpoints
the degree is at least $2+F$ from the crossing, insertion and
full-square arms. Subtract the number of incident deletions to
get the $R$ degree. Impose the nil bound above. All unassigned
vertices have identical degrees in $U,R$, so the residual original
charge also fits the remaining union budget. Try each split of
$p$ between the shores. Subtract the assigned original charges
from the opposite-parity folded budgets. Negative budgets are
impossible. This also discards $p=0$, since $Q_U=0$ would place
the entire charge of four in one shore of capacity two.

## Physical contradiction on a small neighbourhood

[model.py](model.py) groups all 679 endpoint assignments by geometry,
remaining original charge, and the four folded charge bounds. Each
of the 64 formulas requires at least one assignment from its group.
The core contains all corners of the full squares and every
deletion endpoint. For all core sites and their one-step horizontal
neighbours, take the complete star in both shores and their folds.
The same physical slot always uses the same variable. Require the fold
rule, TT equality for the original graph, odd repaired squares, and
original square-freeness on the active shore whenever the four slots
are present. On each included star count the degrees exactly and bound
their charge by the available budgets.

The formulas also use a signed degree identity. Place an odd
shore next to **its own fold**, with crossings $T$. Every square
is odd, including the vertical ones. For its signed adjacency
matrix $A$, with weight $+1$ for selected edges and $-1$ otherwise,
$A^2=8I$. At distance two the two paths cancel by oddness.
As $A\mathbf1=2(d-4)$, at every core vertex
$$\sum_{w\sim v} A_{vw}(d(w)-4)=4.$$
This applies to all four copies. The vertical neighbour in the
identity is in the same shore's companion copy, labelled by
toggling bit 1 of the copy index. It need not have the degree
of the opposite physical shore.

Degrees range from 2 to 8 because $q(1)=10$ exceeds each
available budget. Each degree is represented by thresholds
$d>k$ for $k=2,\ldots,7$. Their nonconstant part counts the
offset above the local minimum. Charge uses weighted thresholds.
To implement the field, take the six indicators for the signed
offset $d-4$ (negative terms at thresholds 2 and 3).
For each indicator $z$ and its effective sign bit $r$ use the
two literals $r\land z$ and $\neg(\neg r\land z)$.
Their sum is $1+(2r-1)z$. This gives a count of 52 over the
eight neighbours before simplifying constants.

## Verification and scope

Use Linux or WSL, Python with python-sat 1.9.dev25, GCC and the
project copy of [drat-trim.c](../../../proof/q6_recheck/drat-trim.c).
From this directory run

    python3 -B controls.py
    python3 -B replay.py

The first command independently checks the scalar list, all shape
images, threshold arithmetic and 37 satisfiable radius-zero
relaxations, checking the returned assignments against every clause.
These partial assignments are local controls only. The second
command regenerates all formulas and checks all 64 archived proofs
with drat-trim in forward mode. It needs no SAT search.
[index.json](index.json) pins sources, row groups, formulas and proofs.
[proof.zip](proof.zip) is 50,922 bytes. The separate [cold check](cold.txt)
used 8.63 CPU seconds, 9.01 wall seconds and 67,552 KiB peak RSS.

The physical reduction is a mathematical argument with executable
coverage checks. The terminal trusts the Python encoding, PySAT
cardinality construction and independent C proof checker. The
Lean pricing and role lemmas cited above do not certify the
complete mixed-case theorem.
