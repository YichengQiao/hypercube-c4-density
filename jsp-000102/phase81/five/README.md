# Five crossing defects and the larger vertical shores at seven

In a square-free 683-edge graph in the eight-cube with exactly
53 even squares, the smallest directional defect count
**cannot be five**. The same tests exclude minimum seven
when the least number of vertical edits on a minimizing
axis, among all closest repairs, is at least two. The
two remaining seven-crossing cases are treated separately.
This computation uses no direction profile.

## Which facet splits can occur?

Fix a minimizing axis with $v=5$ or 7 crossing defects.
Use the [same physical notation](../axis/README.md)
and the same choice of a shortest repair minimizing
its vertical edit count $z$. In particular the horizontal
degree on either side at every vertical site is at most
two. The total length is 15, and all horizontal degrees
are at most four.

Each facet needs at least $l=(15-v)/2$ horizontal edits.
Indeed if one facet can be repaired by a set $A$, toggling
$A$ on that facet and $A\triangle P$ opposite it, where
$P$ is the set of defective crossing squares identified
with horizontal slots, gives a global repair. The third
dimension parity identity proves the opposite facet
is repaired too. Thus $2|A|+v\ge15$. Restricting the
15-edit word shows that the facet repair minimum is at
most $15-l$.

For an independent short verification of the possible
facet defect counts, [small.cpp](small.cpp) uses maximum
degree three for a **shortest facet** repair, since a
seven-edge star flip preserves its horizontal square
parities. It finds no word of length $n=5,\ldots,11$
with cancellation at least $3n-8$, and no word of
length four with cancellation at least five.
Consequently the smaller horizontal defect count
is at least 18 for $v=5$ and 16 for $v=7$.
Both counts are even as each horizontal edit has six
horizontal square incidences. They sum to $53-v$.
This gives four splits for each $v$.

The horizontal parts of a shortest **full** repair
need not be shortest in their facets.
For those parts [the growth procedure](../axis/upper.cpp)
uses the weaker degree bound four. For $n$ edits and
$a$ horizontal defects their cancellation must equal
$3n-a/2$. For both growth methods one can remove an
edit losing at most $\lfloor 2C/n\rfloor$ of the
cancellation $C$, since the sum of the losses is
at most $2C$. The recursive threshold and isometries
are justified in the [earlier copy proof](../../phase80/copy/README.md).

## Two or more vertical edits

Let $R$ be the seven-cube boundary of the vertical
sites $S$, and $t$ the number of edges internal to $S$.
For horizontal words $A,B$ the identity is

$$ |(A\cup B)\setminus R|+|A\cap B\cap R|
     =(15+v)/2-4z+t. $$

It follows by counting the $v$ edges of
$A\triangle B\triangle R$ and using
$|R|=7z-2t$. We have $z\le15-2l\le7$.
For $4\le z\le7$ bipartiteness gives
$t\le\lfloor z^2/4\rfloor$ and the right side
is negative. When $z=3$ at least one link
is necessary. [shore.cpp](shore.cpp) uses every
distance pattern $1,d,d+1$ as in the minimum-nine
proof. The exterior union contains at most one edge.
For each union up to pointwise stabilizers of $S$,
the program enumerates all horizontal subsets and
checks the boundary overlap, facet and crossing counts,
and positive loss on every edit.

With $z=2$ the right side is $(v-1)/2+t$.
Each word has at most four boundary edges by the
two-arm limit. Hence the larger size is at most
$5+(v-1)/2$. [two.cpp](two.cpp) fixes one
horizontal word $B$ of size $m$ up to isometry
and places the site pair. The choice is the larger
word except in certain rows where the other
six-edit catalogue is smaller. The number of
edits of $A$ exterior to $H=B\triangle R$ is

$$ k=(v-1)/2+t-|B\setminus R|\le 2. $$

The program takes every interior subset of the
required size. An exterior edit meets an odd-edit
crossing square and therefore needs a same-layer
edit on some horizontal square by positive loss.
With one exterior edit, it must meet the interior.
With two, the [connectivity theorem](../../phase80/broad/README.md)
ensures that at least one shares a square with
an already placed edit. This edit can be placed
first, and the second must share a horizontal
square with some placed edit. An edge sharing a
crossing square with the opposite layer or a
vertical edit must project to a member of $B$
or be incident to $S$. These extra first-edge
options are included.

One decomposition per isometry class of $H$
suffices. Switching the vertex stars on the
fixed layer at $S$ removes the vertical edits and
leaves $H$, preserving all square parities.
Transport the target and the other layer together.
Substituting the retained decomposition then
gives the same vertical count and the same total
length. Thus optimality in both criteria is preserved.
There is no need for source degrees or deletion
masks to agree between decompositions.

## Zero or one vertical edit at five crossings

Fix the larger horizontal word $B$ up to isometry
and put $n=|A|$. If the words are tied either
may be fixed. With $z=0$, $A$ meets $B$ in five
edges. With $z=1$, let $s$ be the vertical site.
The required intersection with $H=B\triangle R$
has size $8-\deg_B(s)\ge6$. Thus both horizontal
sizes must be at least six. At most two exterior
edits are needed with $z=0$ and at most one with
$z=1$.

[light.cpp](light.cpp) enumerates interior subsets
and adds exterior edges. With $z=0$ the exterior
edges are not in $B$ and connectivity gives an
ordering in which each shares a horizontal square
with a previous edit. With $z=1$ use positive
loss as above. The additional pruning by partial
cancellation uses at most one unit per new pair.
For the larger zero-site searches [last.cpp](last.cpp)
instead places one word by anchoring the first two
common edges in increasing order. It uses every
axis permutation and both orientations of an
anchor. See the [two-anchor coverage proof](../axis/README.md).
Both methods require that for any axis of crossing
count $v'$ and any facet with $w$ edits,
$2w+v'\ge15$, by the same copy argument.

## Extra reductions for these two cases

For any site set $T$, toggling its cut changes
the word length by twice

$$\sum_{x\in T}(4-\deg_W(x))-|E(T)|+2|E(T)\cap W|.$$

The [reduction program](gauge.cpp) checks some
sets of up to four sites. Negative change is
impossible. For zero change a newly edited edge
on the cut must meet a nondefective square by
positive loss for every shortest word. The
program need not find every obstructing set.

Finally it permutes and flips coordinates, encodes
all 53 transformed defective squares by their base
and two-axis mask, and sorts the 53 distinct
16-bit values. The 64-bit sums are only used to
choose coordinate permutations and orientations.
The comparison tests **equality of the complete
53-square records**. Hash collisions or incomplete
isometry reduction can only keep additional words.
Any target with that defect pattern admits the
repair in a retained row since toggling it makes
every square odd. The source and its deletion
mask are reconstructed after this step.

## Counts

| Vertical edits | Minimum | Physical word rows | Deletion masks at depth 20 | Propagation nodes at depth 20 |
|---|---:|---:|---:|---:|
| 3 | 5 or 7 | 46 | 9,772 | 82,385 |
| 2 | 5 or 7 | 8,641 | 1,566,835 | 9,000,460 |
| 0 or 1 | 5 | 141,874 | 25,380,227 | 126,513,534 |

The first two rows include 17 and 344 words at minimum
five and 29 and 8,297 at minimum seven. The last row
starts with 476,615 zero-site and 12,239 one-site
supports. Of their 488,854 rows, 388,120 pass the
explicit cut checks. Comparing 53-square records
leaves 141,874 to check. The depth-20 branch limit
retains 172 roles on 94 of those rows and no other
roles. The depth-60 continuation visits 175,698
nodes and retains nothing. The ledger records the
exact retained masks at 20 and their resolution
at 60. Counts need not be distinct syndromes.

## Verification

The [physical workers](../../phase80/connected/README.md)
apply to all 15-edit repairs in this problem.
Their prior inputs include the universal distance
floor 15, the distance classification at 53, the
minimum number of empty squares and exclusion
of a four-edge transversal of all empties.
The enumeration here is native. No claim is
made that Lean runs the workers or derives
their inherited hypotheses.

~~~sh
python3 -B replay.py --geometry
python3 -B replay.py
~~~

The first command regenerates [the geometry ledger](geometry.json)
using temporary files and GCC C++20. The second
also runs every physical check and compares
[the physical ledger](physical.json). Use Linux
or WSL with Python 3.10+. There is no solver or
external support catalogue dependency in these
two commands. A depth limit retains a branch,
and any roles retained at depth 20 are rerun at 60.

In a fresh Linux build the compilation and geometry
took 52.750 CPU seconds, and the full physical replay
took 387.945 CPU seconds. The two commands together
took 446.707 elapsed seconds and used approximately
217 MiB of temporary disk space. The geometry word
streams and physical ledger matched the initial run.
This repeats the same algorithms, so it is a
reproducibility check.
