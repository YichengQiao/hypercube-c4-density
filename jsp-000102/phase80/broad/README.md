# Every closest repair is connected at 53 even squares

Let $G$ be any square-free 683-edge subgraph of the eight-cube with exactly
53 even-occupancy squares. Let $H$ be **any** fully odd labelling minimizing
its Hamming distance from $G$. On the 15 edited edges $W=G\triangle H$,
join two whenever they lie on a common coordinate square. This graph is
connected. The claim does not assume a direction profile. It leaves open
the connected cases, including the possibility of a 683-edge graph.

The external inputs are the [distance classification at 53](../prior/48.md),
the universal distance floor of 15 for every square-free 683-edge graph,
and the lower bounds of nine on its empty-square count and five on the
minimum number of edges hitting its empty squares. See the
[previous local argument](../../phase79/general/README.md).
The two distance bounds have different scopes. We use the universal
floor even after changing the defect pattern of the target.

## Independent components and shape bounds

Write $M=H\setminus G$, $A=G\setminus H$, $r=|M|$ and $a=|A|$.
Different components meet neither at a vertex nor on a square. Reverting
any components to $H$ leaves a square-free graph. Each component has
strictly more additions than deletions. Otherwise revert that component
and trim the excess over 683 from other additions. There are enough,
since $|H|\le682$. This would create a square-free 683-edge target
closer than 15 to $H$.

Every subset of $W$ is shortest for its own square parity pattern.
Replacing it by a shorter set of identical parity and taking symmetric
difference with the remainder would shorten $W$. For a shortest set of
size $n=1,\ldots,13$, the following are lower bounds on its number of
odd-intersection squares, in order.

$$7,12,15,16,21,24,25,30,31,34,35,36,41.$$

The program rederives the bounds without an external geometry catalogue.
With cancellation $C=\sum_f\lfloor |f\cap W|/2\rfloor$, the defect count
is $7n-2C$. The first four bounds follow from $C\le\binom n2$.
For each other size enumerate all shorter-bound violations by peeling.
Deletion of an edge reduces $C$ by the number of even-count squares
containing it. The sum of losses is at most $2C$, so deleting a
minimum-loss edge retains at least $C-\lfloor2C/n\rfloor$.
This bound is nondecreasing in $C$ for $n\ge2$.
The reverse construction in [peel.cpp](peel.cpp) requires the new edge
to have minimum loss and preserves the recursively computed lower bound.
It forbids stars with more than four edits and adjacent four-edit stars
whose joining edge is unedited, since these cuts shorten the word.
Among axes still unused in the translated point support, freely permute
the new fixed ones into the first positions and a new varying axis into the
next. The normalization from stage 13 uses only translations and coordinate
permutations. Non-unique canonicalization would cost time, without removing
a different orbit. All eight residual lower-bound violations have short
explicit cuts in [checked.json](checked.json).

Defects add across components. Summing the displayed bounds over partitions
of 15 leaves just $11+4,12+3,13+2,14+1$. The singleton has seven defects.
Throughout, let $s$ be the smaller size and $t$ its deletion count.
Strict gain gives $2t<s$. Since $r\ge5$ by the transversal bound and
$|H|=668+2r\le682$, we have $5\le r\le7$. Two positive gains rule out
$r=7$.

## Prices

Put $q(d)=(d-5)(d-6)/2$ and $Q(X)=\sum_v q(d_X(v))$.
Let $P,Z,O$ count full, empty and opposite-pair-only squares. Summing
adjacent pairs in squares gives

$$P+Z-O=3|X|-2048+Q(X).$$

Indeed a square contributes its edge count minus one plus the indicated
correction, and $\binom d2=q(d)+5d-15$.
Hence $|H|\le682$ and each parity shore in $H$ has charge
$K=22-3r$, since every three-edge square contributes one wedge per
shore. For $U=G\cup H$, $P-O-Q=1+3r$. For $G$, $Z-O-Q=1$.

Write $P_s$ for the full union squares meeting the small edits. Each
requires a mixed pair, so $P_s\le t(s-t)$. Applying the same price formula
to $H$ and to $H$ with just the small additions shows that the source
charge on small endpoints is at least

$$3(s-t)-P_s\ \ge (3-t)(s-t).$$

Indeed the changes of degree charge occur only at those endpoints and
adding edges to $H$ cannot produce an empty square.

If $t=0$ no target empty square meets the small edits. If $t=1$ every
such empty contains the single deletion. Any deletion has at least two
private blocking squares whose other three edges are selected in $G$.
Otherwise restore the deletion and remove an addition on the sole blocker
(or any addition if there is none). A blocking square necessarily contains
an addition by the oddness of $H$. This gives 683 edges at distance 13.
Thus the small empty count $z\le5$. Both endpoints of the sole deletion
have target degree at most $7-z$, since the empty squares use different
transverse axes. Therefore $z$ minus their two degree charges is at most
two (check $z=0,\ldots,5$).

## Four edges

The small component has at most 18 defects and hence cancellation at least
five. Its four edges form a star. To see this, their square-sharing graph
has at least five links. A square with at least three of the edits would
lose at least two units relative to the link count, impossible.
A triple of pairwise sharing edges is a star or lies in one square.
Indeed if two are parallel, a third nonparallel edge must join their
endpoints, and three parallel sites cannot form a triangle. Three mutually
incident edges in a cube share a vertex. The two triangles sharing a link
therefore have the same center.

Call the center $x$, source degree $d$, and its added neighbors $y$.
Here $d\ge2$ by the source budget. A missing edge $xy$ has
$d+d_H(y)-7+n_y$ source blocking squares, where $n_y$ counts transverse
axes absent at both ends. This follows by inclusion-exclusion on the
seven transverse axes and source oddness. Each blocker needs a deletion
in this same component, so the number is at most $t$. Each pair of
additions contributes at least one unit to $\sum n_y$ by source oddness.
Consequently
$$\sum_{y}(5-d_H(y))\ge(4-t)(d-2-t)+\binom{4-t}{2}.$$
For $t=0$ this is at least six on four vertices, costing at least
eight on their shore. For $t=1,d\ge4$ at least six on three vertices
costs at least nine. Both exceed $K\le7$.

If $t=1,d=2$, the target has the three additions and one unchanged
selected spoke. Replace that spoke by any unchanged missing spoke.
The three additions coexist with it because their common squares had
both incident sides absent in $H$ and hence just one far side, unchanged
by disconnection. The new target agrees on four selected spokes with
the six in the source switched at $x$. Its distance to this odd source
is $11+2$, impossible.

Finally let $t=1,d=3$. There are two unchanged selected spokes.
Each of their tips lacks all three added directions in $H$, since in
the corresponding square the two far sides are equal by source oddness,
unchanged by disconnection, and cannot both be present in $G$. Also
each pair among the three source-selected spokes forces one far omission.
Thus their tips have combined source degree at most $24-6-3=15$,
and the two unchanged tips alone have combined degree at most nine.
For the signed source adjacency matrix $B$ with entries $2H_e-1$
on cube edges and zero elsewhere, $B^2=8I$. Paths to distance two
cancel by oddness. Applying this to the all-ones vector gives

$$\sum_{y\sim x} B_{xy}(d_H(y)-5)=12-2d.$$

The five missing tips therefore have total deficit at least six,
costing at least seven by integer convexity. The two unchanged selected
tips cost at least one more. This exceeds the shore budget.

## Independent large-component screens

For sizes $12,13,14$ the required defect weights are respectively
$\{36,38\},\{41\},\{46\}$. This follows from the lower bounds and the
pair bound on the small sets. Enumerate with minimum cancellation
$23,25,26$ by the same peeling rule, then test weight and explicit
shortening cuts. At each admissible large role enumerate possible full
square statuses on touched squares through the
[physical parity worker](../../phase79/lights/local.cpp).
[big.py](big.py) builds the variant in a temporary directory.

Source parity is encoded by vertex spins against an odd reference.
Every odd signing has this form since commuting two successive distinct
coordinate flips traverses a square. In a potential full square there
must be a deletion and an odd number of additions. With three or
four edits this forces fullness. With two edits the other two source
sides are equal. Enumerate both possibilities up to the budget for
lost full squares. Reject contradictions of known spin differences,
square truth tables or degree intervals. The initial restricted worker
charges only large endpoints, since no small edit is incident there.
Add the above allowances for the omitted small squares and vertices.
Any unresolved recursion cutoff retains its role.

| Large size | Peeled | Weight and short cuts | Roles with enough potential full squares | Partial survivors |
|---:|---:|---:|---:|---:|
| 12 | 21 | 10 | 991 | 57 |
| 13 | 52 | 2 | 268 | 0 |
| 14 | 6,052 | 1,096 | 71,987 | 1,459 |

### Three small edits

[trans.py](trans.py) finds an explicit square covering the 12 large edits
in each surviving role, with all four vertices incident. Revert the
entire small component to get a square-free target $G_0$ of
$683-3+2t$ edges. This removes the need to know any exterior locations.
Switch the source on each subset of the four sites, writing $W'$ for
the new local edit set, $r'=t+|W'\setminus G_0|$ for the deletions
relative to the original target. The source has $680+2r'-|W'|$
edges and still has $r'\ge5$, because the small edits do not touch the
four sites. The union with $G_0$ requires

$$P-O=1+3r'-9+3t+Q.$$

In the unswitched gauge the small endpoint charge is unchanged from
the source and therefore at least $(3-t)^2$. In the other gauges drop
this extra term. As in the [four-site price](../../phase79/general/README.md),
compute $P-O$ exactly on the central and lateral squares, and upper-bound
the remaining contribution by mixed pairs of outgoing edited spokes.
There are no exterior edits relative to $G_0$. Enumerate all $2^{16}$
remaining target bits at each fixed role. None passes all 16 gauges.

### One small edit

The isolated addition $xy$ has no source blocker, so $d_H(x)+d_H(y)\le7$.
Its two endpoints cost at least four in $H$ and at least one in each
of $U,G$. These improve the initial screen. Choose $x$ of degree
$d\le3$, hence $d=2$ or $3$. In $G$ replace the entire star at $x$
by the complement of the source star. This gains $7-2d$ edges.
Every new full square goes through $x$ and must have one big addition
on a far side. Indeed the two incident source sides were absent, so
the two far source sides were different. Such a square cannot use
$xy$ by disconnection. If at most $7-2d$ distinct big additions cover
the dangerous squares, delete them and pad with other big additions
to remove exactly $7-2d$. The resulting square-free 683-edge graph
has distance $14-(7-2d)<15$ from the source switched at $x$.
There are enough big additions by strict gain.

Thus at least two big additions have endpoints adjacent to $x$,
and at least four if $d=2$. Enumerate all such $x$ and all directions
for $xy$ avoiding any square interaction. [one.py](one.py) assembles
the complete 15-edge worker with the new degree restriction.
Of 117,826 rooted placements, 5,294 pass. [extra.py](extra.py) splits
on $d=2,3$ and bounds the degree of $y$ by $7-d$. During propagation
count distinct possible dangerous additions, requiring at least
$8-2d$. No assignment survives.

## Replay

Run `python3 -B verify.py` under Linux or WSL with Python 3.10+
and g++ supporting C++20. The only other source files needed are
`phase79/general/replay.py` and `phase79/lights/local.cpp`.
The latter is locked by its normalized SHA-256 in the receipt. The
driver regenerates all stages, with unknowns at any depth cutoff
preserved for the next stage. The measured fresh run took 42.18 CPU
seconds and 45.66 elapsed seconds, with peak child memory 161,836 KiB.
This is a paper and native computation. No Lean verification of the
connectivity theorem or unconditional decision for 683 edges is claimed.
