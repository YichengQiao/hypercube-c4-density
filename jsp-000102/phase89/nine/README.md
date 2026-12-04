# Flat distance-fifteen repairs at minimum incidence nine

Consider a square-free 683-edge graph on the eight-cube with exactly
57 squares of even occupancy, at distance 15 from the edge labellings
giving every square odd occupancy. Suppose the least number of even
squares using any one direction is nine. We exclude the case in
which **some** shortest repair avoids **some** direction attaining
this minimum. The argument uses no directional edge quotas. This
calculation does not test graphs in which every shortest repair uses
every minimizing direction.

## Copying a facet

Fix a minimizing direction, identify the two facets perpendicular to
it with one labelled seven-cube, and denote by $P$ the nine slots
of the even crossing squares. Each crossing square has one horizontal
edge at its slot on each facet. Given *any* repair $A$ to odd square
parities on one facet, toggle $A$ there and $A\triangle P$ on the
other facet, leaving the crossing direction untouched. All crossing
squares are now odd. The six square parities in a three-cube sum to
zero modulo two. Applied perpendicularly to any horizontal square,
this proves that its opposite partner is odd, too. The length is

$$
 |A|+|A\triangle P|=9+2|A\setminus P|.
$$

It follows that each facet needs at least three edits. Any repair of
length three on either facet gives a flat shortest repair of length
15 with three slots common to both facets. This argument does not
require a prior flat word. More generally, a flat shortest repair
exists exactly when some facet repair on a minimizing direction
has $|A\setminus P|=3$.

## Geometric coverage

Among flat shortest words on all minimizing directions, minimize
the ordered pair $(m,a)$ lexicographically, where $m$ is the
smaller horizontal length and $a$ the number of even squares
on that side. Put it on side zero of direction 7. The two horizontal
sizes are $m,15-m$, the two defect counts are $a,48-a$, and the
two words have exactly three common slots. Full eight-cube stars
and two-vertex cuts give degree at most four and preclude adjacent
degree-four vertices whose joining edge is absent. These restrictions
also hold for all subwords. By the
[positive-loss result](../../phase85/zero/README.md), in **every**
shortest word each edge occurs in an even number of edited edges
on at least one square through it. Thus a horizontal edit without
such a horizontal square must occupy a common slot.

At $m=3$, $a$ belongs to $\{12,14,16,18\}$. Each pair of the
three edges can account for at most one cancellation. For $a=12$
all three pairs must share squares, with the three squares distinct.
The edges must then form a three-spoke star. Three parallel slot
addresses cannot be pairwise adjacent, two parallel edges sharing
a square can both meet a third transverse edge only on that same
square, and three pairwise incident edges of different directions
form a star in a triangle-free graph. The enumerator checks all
triples, including all three-spoke stars.

When $m>3$, both facet minima on every minimizing direction are
at least four by the choice of $m$. Since the restrictions of
any full 15-edit repair give facet repairs, both facet minima are
at most eleven. The [small-word census](../../phase81/five/README.md)
therefore gives at least sixteen horizontal defects on each side.
The complete ranges are even $a$ from 16 through $\min(32,6m)$
at $m=4,5,6,7$.

### Growing the larger words

For a seven-cube word of size $k$ and defect count $b$, the
cancellation is $c=3k-b/2$. Each square contributes the floor
of half its edit multiplicity. Deleting an edit reduces $c$ by
its loss, the number of incident squares of positive even edit
multiplicity. Sum the losses over all edits to obtain
$2c-2t$, where $t$ is the number of squares with three edits.
Some loss is therefore at most $\lfloor 2c/k\rfloor$.
The [upper-word generator](../../phase81/axis/upper.cpp) reverses
a sequence of minimum-loss deletions, using the monotonicity of
$c-\lfloor 2c/k\rfloor$ in $c$. Renaming unused coordinates and
identifying words by isometries preserve coverage.

For $(m,a)=(3,12)$ the large word has size 12 and cancellation
18. [peel.py](peel.py) uses two alternatives. If the smallest loss
is at most two, the first deletion leaves cancellation at least 16.
Use the backward recurrence from this stronger bound at size 11.
If the smallest loss is three or more, all losses are three and
$t=0$. Thus in every subset, each edit already shares at most three
incident squares with another edit. If it shares $v$ such squares
of which $w$ currently have three edits, completing the word needs
at least $3-v+w$ further edits. The new shared squares need a
partner and each triple needs a fourth edit. These must be distinct
because two squares through an edge have no other common edge.
Apply the latter test only below the stronger recurrence bound.
At size 11 the ordinary recurrence generated 7,980,403 prefixes.
The refined test retains 767,992, without requiring degree three
at vertices of the larger word.

### Placing the two words

For $m=3$ take every three-subset of the large word. [three.inc](three.inc)
computes the lower cancellations from the pairs, counting a triple
on one square only once. For each direction the total defect
incidence is the two internal counts plus the number of slots
of the symmetric difference in that direction.

For $m=4,\ldots,7$ use [flats.py](flats.py) to adapt the
[phase 88 placement search](../../phase88/flat/anchor.cpp).
Index the smaller catalogue by byte size. Root each word at
every possible edge and apply all $6!\times2$ isometries fixing
the unordered root. Store every choice of three common slots that
includes the root, has the second slot at the least address in
its orbit under the root stabilizer, and includes the mandatory
slots. On each streamed word choose every triple, allowing its
first two entries to determine a single motion taking the first
edge to the root and the second to its least address. A compatible
indexed word in the same simultaneous frame must occur in the
index. Look up the third slot and require the actual overlap to
be exactly three. Each directional byte of the preliminary test
is 119 plus the total defect incidence, so its high bit tests
incidence at least nine. No byte can overflow.

The inherited [geometric tests](../../phase81/five/gauge.cpp)
look for explicit shorter cuts and tied cuts with a zero-loss
edit. Other directions give the same copying floor, using their
own number of crossing defects. At $m>3$ any smaller flat pair
on another minimizing direction takes precedence. Switching two
opposite vertex stars in the chosen direction also reduces $m$
if their edit degrees are four on the small side and three on
the large side.

[transfer.inc](transfer.inc) tests a stronger implication even
when the current word uses the other minimizing direction. Take
either horizontal restriction there, possibly toggling one
seven-cube star. It is still a facet repair. The crossing
defect indicator of an edge slot is the XOR of the four edit bits
on its square. Count the resulting facet edits outside $P$.
Fewer than three contradicts the distance floor. Exactly three
permits transfer if the new flat pair is lexicographically smaller.
The test need not try every star.

Finally identify words only by their complete even-square sets
in frames obtained by explicit cube isometries. Incomplete tie
breaking can retain redundant words. Any representative with
the same parity data repairs a realization in that frame. Counts
below are processed charts rather than certified counts of
isometry classes.

## Density and controls

Use the [role restrictions](../../phase87/filters/README.md),
[phase 88 parity acceleration](../../phase88/flat/README.md) and
[physical degree propagation](../../phase80/connected/README.md).
These require the earlier universal distance floor of 15 at 683
edges, the exclusion of four-edge transversals of the empty
squares, and the charge properties of the fully odd source.
There are five to seven deletions from the source. The depth-24
pass forwards all undecided roles to depth 48. A remaining role
at either limit is never counted as a refutation.

Each processed chart has a separate check on 1,792 physical
squares for the facet sizes, defect counts, minimum directional
incidence, degree bound and positive losses. [checks.py](checks.py)
compares 49,018 pre-quotient words across five sampled splits
with an older two-anchor generator, undoing the motions and
comparing the literal sorted edit lists. It shares the input
catalogues and does not independently certify their coverage.
[validate.py](validate.py) explicitly constructs the transported word
whenever the new copying test rejects a case in four stratified
samples. It compares every square parity and checks shortening or
lexicographic descent. The [results](validate.json) cover 7,558
copies and 8,184 one-star modifications.

[Flat89.lean](Flat89.lean) is self-contained. Theorems
`Flat89.transfer` and `Flat89.nested` prove the copying arithmetic
on arbitrary lists of Boolean edge slots. `Flat89.incidence`
proves the loss identity on arbitrary face-by-edge incidence
arrays with row sums at most four. `Flat89.regularFaces` deduces the
size-twelve exceptional rule. Lean 4.19.0 lists only propext,
Classical.choice and Quot.sound for the first two, and only
propext and Quot.sound for the last. The extraction of the
inputs from the physical graph, enumeration, native role tests
and the resulting exclusion are outside this Lean module.

## Results

| Smaller length | Charts | Roles sent to the field search | Roles requiring a retry |
|---:|---:|---:|---:|
|3|12,743,770|6,929,520|17|
|4|7,074,874|4,784,940|0|
|5|6,988,396|2,970,763|0|
|6|6,105,460|2,664,865|0|
|7|4,906,323|2,249,871|0|
|Total|37,818,823|19,599,959|17|

Across 2,320 blocks, 3,959,140 charts reached the field search.
There were 54,620,421 first-pass nodes and ten charts needing
the second pass. **No role remains undecided.**
See [the audit](audit.json) for the per-split counts.

The completed nested runs took 146.63 CPU seconds for geometry
and 544.15 CPU seconds for checking and decisions. The largest
reported geometry peak was 1,926,396 KiB. The totals for the
other splits were 651.02 CPU seconds for lengths four and five
and 535.79 for lengths six and seven. These figures exclude
compilation, exploratory runs and controls. The cold audit
took 22.33 CPU seconds, including comparison of three role
engines on 2,013 charts and all ten retry charts. The placement
and transfer checks took 18.23 and 8.14 CPU seconds.

## Reproduction

Use Linux or WSL, Python 3.11+ with assertions enabled, GCC
C++20 and an AVX2/POPCNT processor. Keep the phase 88 flat
sources and all their dependencies. Run from this folder.

    lean Flat89.lean
    python3 -B audit89.py --summary
    python3 -B checks.py
    python3 -B validate.py
    python3 -B audit89.py

The summary reads every contiguous recorded block. The regular
audit builds in an empty temporary directory, reruns small
complete groups, compares three role implementations on sampled
charts and all retry inputs, and replays all depth-48 decisions.
For complete regeneration use

    python3 -B run.py 12 14 16 18
    python3 -B flat89.py 4 5 6 7

The compressed records contain seed and chart stream hashes,
physical checks, role and field stream digests in consecutive
blocks of up to 16,384 charts, and literal queries for all
retries. The original full search ran in stages. A second
full run was not performed.
