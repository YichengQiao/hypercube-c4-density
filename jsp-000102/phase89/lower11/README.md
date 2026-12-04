# One vertical edit with at most four edits on one facet

In a square-free 683-edge graph on the eight-cube, suppose that
57 squares have even occupancy and the distance to the labellings
odd on every square is fifteen. Suppose the minimum directional
incidence of the even squares is eleven. **No shortest repair
with one edit in a minimizing direction can have at most four
edits on either of its two facets.** The conclusion needs no
directional edge quotas. The other one-edit cases are separate.

## Selection and placement

Use the [flat exclusion](../eleven/README.md) and the
[preceding proof](../nine/README.md) for the copying argument,
positive loss, limited cut switches, and role and propagation
inputs. In particular, a repair of length two in a facet of a
minimizing direction gives a flat repair of length at most
$11+2\cdot2=15$, already impossible. Assume a one-vertical-edit
shortest word as in the claim exists. Over all such words and
minimizing directions choose the least smaller horizontal
length $n$. We need only consider $n=3,4$. Set $m=14-n$ and
put the smaller word $A$ on facet zero of axis 7, the larger
word $B$ on facet one.

If $a$ is the number of internal defects on facet zero, it
equals $6n-2c$ where $c$ sums half the edit multiplicity
rounded down over horizontal squares. Since each pair of
distinct edits shares at most one square, $c\le\binom n2$.
Thus $a=12,14,\ldots,6n$ in both cases. The other facet has
$46-a$ defects. The seed generator uses the original
[minimum-loss recursion](../../phase81/axis/upper.cpp)
at length $m$ and score $3m-(46-a)/2$ with the degree
and double-star restrictions of the preceding proof.

Let $r$ be the unique vertical edit site in the seven-cube
of addresses. Its horizontal degree on either side is at
most two. Indeed, three would give a tied eight-star flip
removing the vertical edit, and four or more a shortening.
Write $q=\deg_B(r)$ and $H=B\triangle\delta\{r\}$. The
crossing defect set is $H\triangle A$ of size eleven, so

$$
 |H|=m+7-2q,\qquad |A\setminus H|=n-5+q.
$$

Thus $5-n\le q\le2$ and at most one exterior edge is needed.
In particular $q>0$, so the site already lies in the
coordinates used by the seed. No such site is lost by the
unused-coordinate ordering in the common generator.

Use [the common generator](../single11/geo.py). For every site
try all subsets of $H$ of the required size, followed by
the exterior edge if required. Its crossing square is
defective, so the last exterior edge must have positive
horizontal loss. At a target score of $\binom n2$, every
prefix of length $h$ must have score $\binom h2$ because
any new edge gains at most the old length. More generally,
$k$ remaining edits add at most $k(2n-k-1)/2$ cancellations.
They increase the incidence in direction $j$ by at most
$k+6k_j$, where $k_j$ of them are in direction $j$.
Hence each direction with current incidence below $11-k$
requires an edit in that direction, and below $5-k$ it
requires two. At equality of the total required edits to
$k$, only deficient directions may be edited.

For any axis $j$ and either facet, let $U$ be the restriction
of the word to its horizontal edges and $P_j$ the crossing
defect set. The lane counters have values $|P_j|$ and
$|P_j|+2|U|$. Copying requires $|P_j|+2|U\setminus P_j|\ge15$,
strengthened to at least 17 at $|P_j|=11$ by the flat
exclusion. The latter slot count uses precisely the
incident crossing squares with even **edit** multiplicity.
A minimizing direction avoided by the word is excluded already.
A minimizing direction with one edit and smaller short
length contradicts the choice of $n$.

## Results

| Short length | Processed charts | Charts reaching propagation | Roles | Nodes |
|---:|---:|---:|---:|---:|
|3|1,138,966|88,485|692,940|643,132|
|4|1,557,242|117,351|482,368|600,267|
|Total|2,696,208|205,836|1,175,308|1,243,399|

No roles survived the first pass. All 169 blocks are contiguous.
The chart counts can include isometric duplicates. See
[the role audit](audit.json). The physical incidence checker
independently reconstructs the 1,792 squares for every chart,
including the vertical endpoint degree restriction.

## Verification and costs

[The placement check](check.json) covers 355 seeds spread
over the eleven input banks. An independent recursive
generator [check.cpp](check.cpp) visits sites in the
original cube, reconstructs the sets of inside and exterior
edges, and updates the physical square parities without the
packed deficit or prefix tests. It and the fast search
return identical literal supports on all 22,292 placements
before the cut and isometry tests. We also permute seven
coordinates, translate by 93 and reverse the seed order.
The transported placement list matches exactly. The final
chart counts may vary after a change of labels because the
quotient need not break every tie.

For the full cold replay, [replay.py](replay.py) instruments
the quotient. For each attempted insertion it checks the
coordinate permutation, applies the announced motion to
the physical edit edges and toggles every incident square
in an independent array. It compares the exact 57-square
result with the stored key, including all discarded
duplicates. Equal keys therefore describe genuinely
isometric target syndromes. One repair suffices for any fixed
syndrome because toggling that support in any graph with
these defects gives an all-odd source. The roles are
enumerated anew for that support.

The discovery runs used 147.47 CPU seconds for geometry with
cached seed banks and 72.41 for decisions, excluding setup.
The placement control with cached seeds took 8.97 CPU seconds.
A fresh role audit took 28.59 seconds, comparing 866 charts.

A second complete run, in two fresh directories, regenerated
all 2,885,459 seed rows and all eleven chart streams, checked
3,437,151 isometry witnesses and repeated all 169 decision
blocks. The outputs agreed byte for byte as tested by the
recorded hashes. This run took 97.30 and 237.79 CPU seconds
including compilation, with peak child RSS 281,500 KiB.
See [length three](cold3.txt) and [length four](cold4.txt).
The shared geometry generator used here has SHA-256
`0e1c9381522b19c4d505ef07fd5af5a7e9eae72bbd4b7d570d05118e0a762488`.

Run from this directory on Linux or WSL with the build
requirements of the preceding proof.

    python3 -B audit.py --summary
    python3 -B audit.py
    python3 -B check.py
    python3 -B replay.py

The summary checks recorded blocks and the ordinary audit
regenerates small complete rows and compares three role
engines. The placement check also regenerates the input
banks by default. For the last command, passing 3 or 4
selects one short length. It compiles and generates all
inputs in a fresh directory, including the seed banks.
Each complete replay checks every input digest, stream
digest and role block. These are native computer-assisted
checks. No Lean theorem for the complete physical
enumeration or propagation is provided here.
