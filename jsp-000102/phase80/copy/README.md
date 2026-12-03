# A minimizing nine-crossing axis cannot have a three-edit facet

Consider a square-free 683-edge subgraph of the eight-cube
with exactly 53 even squares and minimum directional defect
count nine. A defect is a square with even edge occupancy.
**Neither facet orthogonal to any minimizing axis admits
a fully odd repair of size at most three.** This statement
uses no restriction on the directional edge counts.

The new case is the entire 12+32 split. The previous
seven-dimensional repair bound at twelve defects is three.
Together with the separate 16+28 exclusion, the earlier
14+30, 20+24 and 22+22 exclusions and the stage-47
parameter table, the only remaining split at minimum nine
is 18+26, with minimum repair size four, five or six on
the 18-defect facet. This computation alone does not
resolve those cases or other minimizing counts.

## No upper repair or vertical shore list is needed

Choose the distinguished axis last and put the chosen
facet below. Let $A$ be a lower repair of size $k\le3$.
Identify crossing squares with edges of the seven-cube.
The set $P$ of defective crossing squares then has
size nine. The horizontal repair $A$ below and
$B=A\triangle P$ above repairs every crossing square,
without editing vertical edges. It repairs every upper
square as well. Indeed the six occupancy parities in
any three-face xor to zero, because every physical edge
occurs twice. The repaired lower square and the four
repaired crossing squares are odd, forcing the sixth
square to be odd too.

The universal lower bound 15 for a 683-edge target thus
gives $15\le k+|B|\le2k+9\le15$. Consequently $k=3$,
$|B|=12$ and $A\subset B$. In particular the combined
word is shortest, even if $B$ is not shortest in its
own facet. We may enumerate the entire upper support
first and test each of its 220 triples in the lower facet.

Three edits give 12, 14, 16 or 18 horizontal defects.
Indeed their total number of square incidences is 18
and any pair shares at most one square. The upper
facet has respectively 32, 30, 28 or 26 defects.
The upper support therefore has cancellation at least
$(6\cdot12-32)/2=20$, where cancellation is
$C(R)=\sum_f\lfloor|R\cap f|/2\rfloor$.

## Geometric enumeration

A shortest eight-cube word has maximum degree four.
Adjacent degree-four vertices must have their joining
edge in the word. Otherwise toggling the cut around
the two vertices replaces eight edits by six. These
obstructions also exclude any partial upper support
already violating either condition, since adding edges
cannot repair the latter violation without exceeding
the degree cap. Every cut preserves square parities.

The generator [upper.cpp](upper.cpp) builds upper
supports up to cube isometry with minimum final
cancellation 20. Removing a minimum-loss edge from
a word of length $i$ leaves at least
$c-\lfloor 2c/i\rfloor$ units of cancellation if its
cancellation is $c$. Indeed the loss counts incident
squares with two or four edits and the sum of losses
is at most $2c$. The displayed lower bound is
nondecreasing in $c$ for $i\ge2$. Starting with
one edge therefore suffices. When adding an edge,
previously unused coordinates may be permuted to
place its constant-one bits first and any new edge
direction next. Canonicalization only uses cube
isometries. Unused coordinates can always be matched
to preserve the normal axis during the upper growth.

[copy.cpp](copy.cpp) places every triple, computes
all eight crossing weights on physical squares and
requires minimum nine and sum 106. By the
[positive-loss theorem](../../phase80/connected/README.md),
every edited edge must occur in a nondefective square.
Flipping any four-edit star gives another shortest word,
so the same condition holds for every edge of that
star. The final isometry reduction is on actual
15-edge words, which may share a defect pattern.

## Physical rejection

Toggling a surviving support in an actual graph with
the corresponding defect pattern gives a fully odd
source. Its deletion mask is among those tested,
irrespective of the original decomposition.
The [physical workers](../../phase80/connected/README.md)
use the earlier universal distance floor and
four-edge empty-square transversal exclusion. Their
degree, square and star tests reject only contradictions.
A branch reaching depth 20 without a contradiction
is retained for a second pass at depth 60. Of 13,861,259
roles in 78,466 rows, exactly one survives depth 20. It
is row 71171 (zero-based), mask 11009 in the 14+30 case.
The second pass rejects it in 1,313 nodes. No role remains.
Depth 20 used 89,796,049 nodes. The new 12+32 case alone
accounts for 12,351,023 roles and 80,030,268 nodes.

| Horizontal defects | Upper supports | 15-edge words |
|---|---:|---:|
| 12+32 | 16,686 | 70,518 |
| 14+30 | 1,541 | 5,220 |
| 16+28 | 172 | 2,725 |
| 18+26 | 16 | 3 |

Counts within each row are for isometry classes of
edit supports. The same syndrome may occur in several
rows or several times in one row. In the receipt
the placed and positive counts refer to lower triples
before the final isometry reduction.

## Replay

Run on Linux or WSL using Python 3.10+ and GCC C++20.

~~~sh
python3 -B replay.py
~~~

The script builds all four workers in temporary storage
and compares the four stream hashes and all counts
with [checked.json](checked.json). It verifies that
each row reaches the physical worker exactly once.
This is native enumeration with earlier mathematical
and computational inputs. No Lean theorem about the
complete enumeration is claimed. In the initial Linux run
the four workers used about 331 CPU seconds excluding
compilation. The first propagation pass was divided after
5,000 and 58,275 rows. The replay combines those segments
into a single pass and checks the resulting stream hash.
