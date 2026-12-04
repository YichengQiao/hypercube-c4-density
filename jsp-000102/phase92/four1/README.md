# Four deletions and one insertion

Let $G$ be any square-free edge set in the eight-cube with at least
683 edges. Fix any vertical axis. Keeping the vertical edges, it is
impossible to make the squares in both horizontal seven-cubes odd by
deleting four edges and inserting one. This exclusion uses the
following mathematical reduction and **1,075 independently checked
DRAT refutations**. It assumes no upper bound on $|G|$, no prescribed
column counts and no global distance or defect bound.

## Scalar prices

Write $R$ for the repaired graph, $M$ for the four deletions,
$e$ for the insertion and $U=G\cup R$. Let $T(x)$ indicate a
selected vertical edge at horizontal address $x$. Call a slot TT
if both its vertical bits are one and UU if both are zero.
Let $Y,Z$ count TT and UU deletions and $u$ indicate a non-TT
insertion. Write $L$ for the number of TT slots with both
horizontal edges missing in $G$.

The charge at degree $d$ is $q(d)=(d-5)(d-6)/2$. Its total on
$R$ is $Q$. The fold keeps $T$ and toggles precisely the horizontal
slots with equal crossing bits. Denote its charge by $Q'$.
[Sectors76.identity](../../phase76/next/Sectors76.lean) gives, on each
shore, a nonnegative integer $b$ such that the original charge on
either parity plus the folded charge on the other is $1+3b$.
The two parameters sum to $p$, so $Q+Q'=4+6p$.
[Tight92.exactCost](../Tight92.lean) yields
$$Q+p+2(Y+u+L)+4(|G|-683)=12.$$
Thus $Q+p$ is even and at most $12-2(Y+u)$. We allow up to
$J=(12-Q-p)/2-Y-u$ vacant TT slots. We never assume all TT slots
are occupied when $J>0$.

Let $F,O$ count full and opposite-only horizontal squares in $U$.
The exact union price is
$$12+Q_U+O+Z=Q+Y+F.$$
To verify this, write $q(d)=\binom d2-5d+15$. Each horizontal
square in $R$ has one or three edges, so its number of selected
corners equals its edge count minus one. After adding $M$ it
still has that many corners relative to its new edge count,
adjusted by $+1$ if full and $-1$ if opposite-only. The total
increase in horizontal wedges is $24+F-O$, since each of the
four restorations adds to the edge count on six horizontal squares.
Mixed wedges increase by $4+Y-Z$. The total degree increases by eight.
This proof applies even to three restorations on one square.

A full horizontal square contains $e$ by square-freeness of $G$.
It also contains an odd number of edges of $M$, by oddness of $R$.
Distinct squares through $e$ share no other edge. Hence $F\le4$.
The two prices force $F\ge2$, $p\le4$ and
$Q_U\le Q+Y+F-12-Z\le2$. Every $U$ degree is between four and seven.

## Every placement on both shores

Normalize $e$ to $(0,1)$ on the lower shore, with the $F$ full
squares using the next $F$ coordinate bits. Bit 7 indicates the
other shore. If a full square contains three eliminations, then
$F=2$ and the other full square contains one. The code handles
this directly, with the triple on bit 1 and the singleton either
incident or parallel to $e$. Otherwise put one deletion on each
full square. Permuting the $F$ chosen bits and reflecting bit
zero sorts the left, right and parallel roles. Record the
remaining $4-F$ deletion slots separately. These can be on the
opposite shore.

For each deletion $xy$, let $b_e$ count its horizontal squares
with the other three edges present in $R$. It is one for a sole
deletion on a full square and zero otherwise. In the six transverse
directions, oddness makes two selected arms equivalent to a
blocker. Counting arms therefore gives
$$d_R(x)+d_R(y)\le6+b_e+T(x)+T(y).$$

For $F=2$ the prices give $Q+Y=10$ and $Y\le1$. Hence $Q_U=0$.
If the full squares have singleton deletions, there are two
additional deletions. An additional deletion disjoint from the
other three would have $d_R\ge4$ at both ends. The last inequality
then makes it TT. Thus the two additional deletions cannot both
be isolated. This is the only preliminary locality restriction.
Try all pairs meeting each other or with at least one edge meeting
the singleton deletions. For $F=3$ try every remaining slot in
either shore. For $F=4$ none remain.

[roles.py](roles.py) removes repetitions by permutations fixing
the set of the chosen axes, allowing exchange of the two insertion
endpoints, and retaining only actions preserving the already
assigned singleton deletions. [geometry.py](geometry.py) separately
generates the 896 horizontal edges from distances of labelled
vertex pairs and checks equality of the full sets after expanding
the normalized forms. Labelled counts below fix the insertion and
which $F$ transverse axes are used. [controls.json](controls.json)
shows 500 and 1,291 endpoint assignments with an opposite-shore
deletion for $F=2$ and $3$, respectively.

| $F$ | Scalar tuples | Labelled configurations | Normalized configurations | Endpoint assignments | Boolean formulas |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 187,190 | 5,711 | 512 | 267 |
| 3 | 7 | 23,922 | 1,062 | 4,180 | 749 |
| 4 | 16 | 81 | 9 | 1,036 | 59 |

## Endpoint tests

Assign the crossing bits and union degrees on all edit endpoints.
A crossing bit is shared by both copies. The union degree at
the insertion endpoints is at least $1+F+T(x)$. Subtract the
number of incident deletions to get the original repair degree.
Off the endpoint set, $R$ and $U$ have the same degrees, so
the unassigned repair charge $K$ fits the unspent union budget.
If all edits lie on one shore, the assigned repair charge cannot
exceed $2+6p$. Try every split of $p$ between the shores and
subtract the assigned charges from the opposite-parity sector
budgets for the fold. All folded degrees are positive, since
$q(0)=15>1+3p$.

For a second test, place each repaired shore beside its own
fold with the same crossings. Every square of this eight-cube
is odd. Its signed adjacency matrix $A$ has weight $+1$ on
selected edges and $-1$ otherwise. Cancellation of the two
signed paths across each square gives $A^2=8I$. Since
$A\mathbf1=2(d-4)$, we have $A(d-4)=4\mathbf1$.
Equivalently, at a degree-$d$ vertex the eight terms
$6-d(y)$ on selected links and $d(y)-5$ on missing links
sum to $3d-12$.

The function `valid` bounds this sum below using known horizontal
neighbour degrees and edge states. If the state is unknown take
the smaller term. Each unknown degree contributes at least minus
its charge, so the combined unknown part is bounded below by
$-K$. Try every individually affordable folded degree for the
vertical term. At a joined address the sum of both physical
degrees changes on folding by twice the number of incident TT
deletions plus twice the number of incident vacant TT slots minus
twice the number of incident TT insertions. Use $J$ for an upper
bound on the vacant slots, and $6+K$ for any unknown original
degree. Require an affordable pair of folded degrees satisfying
this upper bound. Sum the minimum achievable charge on each side
separately over distinct addresses. Every test weakens a necessary
condition, allowing the two minima to use different choices.

## Refutations and reproduction

Each formula groups endpoint assignments with the same four
deletions, normalized full squares, vacancy budget, residual
charge and four folded sector bounds. [model.py](model.py)
retains the full stars at all edit or full-square addresses and
their immediate neighbours, in both shores and their folds.
It imposes oddness of the two repaired shores on all visible
squares, the fold rule, square-freeness of the original active
shore, the TT occupancy and vacancy constraints, a disjunction
of endpoint assignments, and exact degree sums. It bounds
all charges within the modelled region by the corresponding
residual budgets. It also imposes the signed degree identity
at the core sites in all four copies. The vertical neighbour
in that identity is the companion fold, regardless of which
physical shore is opposite. The seven thresholds $d>1,\ldots,d>7$
use the earlier [signed count construction](../../phase91/mix3/README.md)
with total $8\cdot7+4=60$.

Use Linux or WSL, Python with python-sat 1.9.dev25, GCC and
the project copy of [drat-trim.c](../../../proof/q6_recheck/drat-trim.c).
Run from this directory.

    python3 -B geometry.py
    python3 -B controls.py
    python3 -B replay.py 2
    python3 -B replay.py 3
    python3 -B replay.py 4

The first command checks the geometry, scalar ranges and threshold
prices. The second checks a sample of satisfiable radius-zero
relaxations against all their clauses. The three replay commands
regenerate the groups and Boolean formulas and apply the independent
C checker in forward mode to each archived DRAT proof. These
commands require no SAT search. Each index records all formula,
board and proof hashes and rejects any missing decision.

The 1,075 formulas contain 89,371,698 clauses in total. The three
archives occupy 1,458,486 bytes. Original solving and proof checking
used 268.83 CPU seconds. The preliminary console display retained
an obsolete count of 679. [generation.json](generation.json) preserves
the original source hashes and timings with board counts summed from
the actual groups. The final driver fixes the display and explicitly
rejects pending cases. The threshold comment was corrected. The
formula and proof hashes remained unchanged. The final independent
replay followed by certificate comparison took 244.05 CPU seconds
and 248.13 summed wall seconds, with peak RSS 92,096 KiB across
the [two-square](cold2.txt), [three-square](cold3.txt) and
[four-square](cold4.txt) runs. The geometric and radius-zero
controls used another 3.39 and 16.49 CPU seconds.

The Lean inputs give physical pricing identities. The placement
coverage, implementation of the Boolean constraints and DRAT
refutations here are external to Lean. The phase-92 kernel checks
for [three deletions and one insertion](../mixkernel/README.md)
concern a different family of formulas.
