# Three vertical positions at 53 even squares

A square-free 683-edge graph of the eight-cube with exactly 53
even-occupancy squares cannot have the following configuration.
On a minimizing axis there are nine crossing defects and
16 and 28 horizontal defects. In the two-layer normalization
the minimum horizontal repairs have respectively four and eight
edits, and the vertical edit shore has three sites. There is
no restriction on the directional edge counts or the mutual
distances of the three sites.

This closes the last row of the **16+28** split. The parameter
table of stage 47 lists ten rows. Stage 51 finite closes the
four rows with lower repair size three. With lower size four,
stage 53 finite closes upper-size/shore-size pairs
$(7,4),(9,4),(10,1),(10,3)$, and
[the two-position result](../../phase80/ledger/README.md) closes
$(9,2)$. This computation covers $(8,3)$. It does not test
other horizontal splits, such as 12+32 or 18+26.

## Independent upper enumeration

Use the physical edge encoding $8x+i$ with $x_i=0$. Place the
distinguished axis last. Let $A,B,S$ denote the lower, upper
and vertical edits, using common seven-cube addresses. Since
$B$ is shortest and its stars have seven slots, its maximum
degree is at most three. In a support $R$ define cancellation by
$C(R)=\sum_f\lfloor |R\cap f|/2\rfloor$. Each upper edit occurs
in six horizontal squares. Hence $C(B)=(48-28)/2=10$.
Computing cancellation on the eight-cube for a support in a
single facet gives the same result because every additional
square there contains at most one edit.

Deleting an edge reduces cancellation by the number of incident
squares having two or four edits. Summing these losses gives
at most $2C(R)$. In a support of size $i$ let the last-added
edge be one of minimum loss. Its loss is at most
$\lfloor 2C(R)/i\rfloor$. Reverse this argument recursively.
The function $c-\lfloor 2c/i\rfloor$ is nondecreasing for
$i\ge2$, so using the minimum required $c$ at size $i$ yields
a valid lower threshold at size $i-1$. [upper.cpp](upper.cpp)
rebuilds every possible upper support up to isometry this way.
Outside the span of the current support it orders the new
constant-one bits first and the new edge axis, if any, next.
Permuting previously unused axes suffices. It retains 1,329
upper representatives, with no external seed list.

## Why one decomposition per projection suffices

Write $X=B\triangle\partial S$, where $\partial S$ is the
seven-cube edge boundary. Flipping the vertex stars at the
upper copy of $S$ changes the repair to $A$ below and $X$
above, with no vertical edits. Neither this operation nor any
vertex cut changes square parities. Thus the entire defect
set depends only on $(A,X)$, and there are $|A\triangle X|=9$
crossing defects. The universal repair-distance lower bound
15 gives $|X|\ge11$ and the crossing count gives $|X|\le13$.
Its size is odd.

[all.cpp](all.cpp) visits every unordered triple for each
upper representative. If $b$ of the eight upper edges cross
its boundary and $c$ edges join sites inside the triple,
$|X|=29-2(b+c)$. Since $c\le2$, necessarily $b\ge6$.
The xor of the three incident edge masks precisely counts
boundary hits. Geometric canonicalization uses vertex
translations and permutations of varying coordinates. For
supports in one facet, unused axes may be matched so that
the distinguished axis is fixed.

Keep the first $(B,S)$ per isometry class of $X$. Every $A$
from a discarded decomposition transports to the retained
$X$ by the **same** isometry, applied simultaneously to both
facets. The transported target therefore has the 15-edit
repair built with the retained $(B,S)$, even if that repair
differs from its original repair. Its deletion count can
change and is tested anew. This argument needs only equality
of the represented square parities.

For $|X|=13$ take all four-subsets. For $|X|=11$ take
every three-subset plus one external horizontal edge. This
edge must share a square with some member of the triple.
Three edits yield at least $18-2\binom32=12$ horizontal
defects because a pair can share at most one square. An
isolated fourth edit would give at least 18 instead of 16.
Count the eight crossing weights directly, requiring sum 106
and minimum nine. The vertical count remains nine, and
the upper layer has 28 defects, so the lower layer has 16.

Any such repair under the 683 hypothesis is shortest, and
by the [positive-loss theorem](../../phase80/connected/README.md)
every edit has positive loss. A star containing four edits
can be flipped with length unchanged, so all its edges must
also occur in a nondefective square. A larger star would
shorten the repair. The canonical forms of the surviving
15-edge supports group actual repairs. Distinct repairs
may still give the same defect pattern.

## Replay and scope

The [physical worker](../../phase80/connected/README.md)
and its inherited assumptions are unchanged. It enumerates
all possible deletion masks of sizes five through seven,
requiring two candidate private full union squares per
deletion and at least $1+3r$ potential full union squares
for $r$ deletions. It checks the signed source, actual
square constraints, degree charges and star replacements.
Reaching the depth limit of 20 without a contradiction
retains a role. The universal distance floor and the exclusion
of four-edge transversals of target empty squares remain
inputs. This is a native exhaustive computation.

| Upper supports | Projected supports | 15-edge supports | Roles sent to the worker | Propagation nodes | Retained |
|---:|---:|---:|---:|---:|---:|
| 1,329 | 6,553 | 120,903 | 16,979,293 | 91,759,750 | 0 |

Run on Linux or WSL with Python 3.10+ and GCC supporting C++20.

~~~sh
python3 -B replay.py
~~~

The four compiled workers took about 153 CPU seconds in
the initial run, excluding compilation. The initial 2,400-row
pilot took 1.7 CPU seconds for the two role workers.
The script regenerates all four streams in temporary storage
and compares counts and hashes with [checked.json](checked.json).
In its geometry array, the first row gives the three support
counts. Subsequent rows give the distance index, triples
reaching the size test, first retained projections, and
accepted placements before final support deduplication.
Distance index zero means no adjacent pair, otherwise the
sorted distances are $1,d,d+1$. These indices describe the
retained decompositions only. The script checks that every
support reaches the physical worker exactly once, in order.
It does not rerun the preceding theorems or certify this
enumeration in Lean.
