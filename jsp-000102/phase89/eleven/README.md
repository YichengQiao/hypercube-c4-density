# Flat repairs at minimum incidence eleven

Consider a square-free 683-edge graph on the eight-cube, with 57 even
squares and Hamming distance 15 from the edge labellings giving every
square odd occupancy. Suppose the least number of even squares
containing any one direction is eleven. We exclude the case where
**some** shortest repair avoids **some** direction attaining that
minimum. No assumption on directional edge counts is needed.

## Coverage

Use the [preceding flat-word proof](../nine/README.md), including its
positive-loss and density inputs. Here the set $P$ of even crossing
slots of a minimizing direction has size eleven. Copying a repair $U$
of one facet across as $U\triangle P$ produces a full repair of size
$11+2|U\setminus P|$. Each facet therefore requires at least two
edits. A facet admitting a two-edit repair already gives a flat
shortest word.

Among flat shortest words on all minimizing directions choose the
least pair $(m,a)$ of smaller length and corresponding horizontal
defect count, in lexicographic order. Put that facet in layer zero.
The lengths are $m,15-m$, the defects $a,46-a$, and the number of
common slots is two. We test $m=2$ with $a=10,12$ because two
distinct edges share at most one square. For $3\le m\le7$ we use
every even $a$ satisfying $0\le a\le 6m$ and
$0\le46-a\le6(15-m)$. No prior lower bound on either horizontal
defect count is needed. Each partial facet word extends by all
placements allowed by the minimum-loss recursion.

### The length-thirteen threshold

If a word of length thirteen has cancellation $c=21$, we may
demand cancellation at least 16 at length eleven. To prove this,
delete a minimum-loss edge twice. The sum of the losses is
$2c-2t\le42$, with $t$ the number of squares containing three
edits. If the first loss is at most two, the remaining score $d$
is at least 19 and $d-\lfloor d/6\rfloor\ge16$.

Otherwise at least ten edges have loss three. Colour these edges
red. They have at least thirty incidences with squares of positive
even multiplicity. All other edges together have at most twelve
such incidences. Some even-multiplicity square therefore contains
two red edges. Choose either of these minimum-loss edges first.
The other now has loss two because their common square is unique.
Choosing a minimum for the second deletion leaves score at least
$21-3-2=16$. The bound is existential, so the recursion permits
**all** choices of a minimum, without fixing a tie-breaking rule.
This is the only additional bound in the facet generator.

### Placing the pair of common slots

Keep one facet fixed up to isometry. Try each unordered pair of its
edges in input order as the two common slots. Move the first to edge
zero, then move the second to its least address under the 1,440
isometries fixing the first unordered edge. On the banked facet try
every possible first edge and all 1,440 residual motions. Keep
rooted images indexed by the second address, and check the actual
intersection size. This covers every possible relative position.
A word with no horizontal even-multiplicity square through some
edit requires that edit to occupy one of the two common slots
by positive loss in the full word.

The packed test adds the two horizontal direction-incidence
vectors and the two vectors counting edited slots by direction,
then subtracts twice the contribution of the shared slots.
This gives the incidence vector on the seven remaining axes when
the intersection has size two. A byte offset of 117 tests the
threshold eleven via the high bit. No byte carries occur because
the total number of horizontal defects is 46 and there are 15
slots before the subtraction. Other intersection sizes are
independently rejected. The direction, degree, switch, transfer,
full syndrome and role checks are as in the preceding proof.
Every early transfer either shortens or gives a lexicographically
earlier pair. Skipping a possible transfer can only retain more
candidates. Signature equality uses the actual sorted image of
all 57 squares under a cube isometry.

## Results and reproducibility

| Smaller length | Charts | Roles sent to propagation |
|---:|---:|---:|
|2|3,624,946|628,783|
|3|3,463,053|1,079,225|
|4|3,564,737|480,890|
|5|1,928,615|223,292|
|6|1,403,611|198,905|
|7|1,310,097|97,371|
|Total|15,295,059|2,708,466|

The [audit](audit.json) covers all 82 parameter choices. Across
942 nonempty blocks 655,542 charts reached propagation.
All 2,708,466 roles were refuted within the first depth limit
in 5,290,308 nodes. There was no retry. Counts refer to processed
charts and can include isometric duplicates.

The accepted runs used 309.12 CPU seconds for geometry and
340.52 for decisions, excluding compilation. The largest
reported child peak was 675,292 KiB. The two-stream comparison
took another 107.77 CPU seconds, the placement control 29.11
and the transfer control 9.17. The discarded length-three to
length-seven batches below took 202.44 CPU seconds, excluding
compilation, pilot jobs, controls and an earlier interrupted
empty-bank trial of roughly 68 CPU seconds.

An exploratory two-anchor version skipped clearing the presence
array on unsuccessful lookups. The independent placement control
detected missed words. Its length-three through length-seven
decisions were discarded and those groups regenerated. The
single-iteration inner loop now guarantees cleanup on every
lookup. When the bank has length two, it contains only the
anchors themselves, so stale entries cannot affect the overlap
test. Both full length-two streams and their physical checks
were regenerated and found identical. Their decision records
are retained. See [the comparison](twocheck.txt).

The [placement control](checks.json) compares 65,338 literal
words with a separate two-anchor engine. It also applies a
permutation of all seven horizontal coordinates, translation
by 93 and a reversed edge order, then compares all words with
the physically transformed original lists. All six samples
are nonempty. The [transfer control](validate.json) constructs
the alternative support and checks every square parity for
14,569 direct copies and 65,020 one-star copies.

Run from this directory on Linux or WSL using the prerequisites
of the preceding proof. No command below writes over the
recorded evidence.

    python3 -B audit11.py --summary
    python3 -B checks11.py
    python3 -B validate11.py
    python3 -B audit11.py
    python3 -B twocheck.py
    python3 -B eleven.py 2 3 4 5 6 7

The first command checks the recorded contiguous blocks. The
regular audit also recalculates small full groups, compares
three role generators and replays every second-pass query.
The last command regenerates all charts and decisions.

## Lean boundary

With Lean 4.19.0, compile the earlier module in a fresh directory.

    build=$(mktemp -d)
    (cd ../nine && lean -o "$build/Flat89.olean" Flat89.lean)
    LEAN_PATH="$build" lean Eleven89.lean

[Eleven89.lean](Eleven89.lean) proves the copying arithmetic
and the red pair incidence assertion. The printed axioms for
both are propext, Classical.choice and Quot.sound. The physical
interpretation, uniqueness of the square shared by two distinct
edges, completeness of the generated placements, native role
checks and final exclusion are outside these Lean theorems.
