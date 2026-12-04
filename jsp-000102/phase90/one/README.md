# One vertical edit at minimum incidence thirteen

Let a square-free 683-edge eight-cube graph have 57 even squares,
minimum directional incidence 13, and minimum distance 15 to an
all-odd edge labelling. Invoke the [flat exclusion](../flat/).
Then **no shortest repair edits exactly one edge in any direction of
incidence 13**. This computational exclusion has no directional
edge-count assumption. It does not address repairs using at least
two edits in every minimizing direction.

## Coverage

Use the [preceding one-edit argument](../../phase89/single11/README.md),
including its positive-loss theorem, minimum-loss recursion and
propagation tests. Choose, over all one-edit directions of minimum
incidence and all shortest repairs with that property, the smallest
possible size $n$ of the smaller horizontal list $A$. Write $m=14-n$
for the size of the larger list $B$. In a tie put the smaller
horizontal syndrome weight on the $B$ side. The weights $a,b$ sum
to 44. The two endpoints of the sole vertical edit have horizontal
degree at most two, since three gives a flat shortest repair by
switching the vertex, and four or more shortens it.

Write $R$ for the star of the vertical address $x$ in the
seven-cube, $k=|B\cap R|$ and $L=B\triangle R$. The crossing
syndrome $A\triangle L$ has size 13, so
$$
 |A\setminus L|=n-4+k,\qquad |A\cap L|=4-k .
$$
This gives $2\le n\le7$ and at most five exterior edits. Enumerate
all $x$ with $4-n\le k\le2$, ordering unused terminal coordinates
by their bits in $x$ as in the preceding calculation. For $k=0$
some interior slot must touch $x$ by positive loss of the vertical
edit.

There is a stronger degree restriction at any address $y$. Switching
the two corresponding vertices preserves the vertical edit list
and changes the two horizontal lengths by $7-2d_A(y)$ and
$7-2d_B(y)$. If $d_A(y)=4$ and $d_B(y)\ge3$, this shortens the
repair or preserves its length with a smaller $n$. Hence
$d_B(y)\ge3$ implies $d_A(y)\le3$.

Cancellation in a length $l$ list with weight $s$ equals $3l-s/2$
and is at most $\binom l2$. The generator rechecks the upper bounds
7 and 9 for lengths five and six and the prefix limits from the
preceding calculation. For length four it checks that cancellation
five is impossible and cancellation six forces a four-edge star.
Indeed, at cancellation at least five, at least five of the six
pairs share squares. No square has three edits, since three or more
would waste at least two pairs relative to cancellation. Two edits
each share a square with every other edit. These two cannot be
parallel, since a third edge sharing a square with both parallel
edges would lie in their square. For two incident edges, an edge
sharing a square with both either passes through their common
vertex or lies in their square. Hence all four edges form a star,
with cancellation six.

In the star case $k=0$ is impossible. Indeed, then all four edits
lie in $L$ and the star center differs from $x$ by the degree bound.
At most one of its four edges touches $x$, so at least three belong
to $B$, contradicting the stronger restriction at the center.

For $n=2,\ldots,7$ all even $b$ from $44-6n$ through
$34,32,32,28,26,22$ respectively are tested, except the empty
case $(n,b)=(4,30)$. Every remaining exterior edit needs positive
loss in a horizontal square. The arguments bounding required
cancellation and next-insertion loss are unchanged with five edits
remaining. The directional incidence floor in the vector test is
now 13. A copied flat repair must have size at least 17 at incidence
13, and at least 15 elsewhere. A one-edit direction of incidence
13 with smaller side shorter than $n$ contradicts the choice of $n$.

## Results

Counts are processed inputs and can include isometric duplicates.
A role identifies which edits delete edges from the all-odd source.

| Smaller size | Fixed lists | Retained charts | Charts with roles | Roles | Field nodes |
|---:|---:|---:|---:|---:|---:|
|2|245,326|37,393|1,734|6,510|3,372|
|3|53,132|32,180|2,608|10,441|10,140|
|4|194,457|38,770|1,275|4,964|5,695|
|5|6,782|24,973|800|2,479|1,893|
|6|1,236|20,305|595|1,761|659|
|7|36|11,223|563|1,371|292|
|Total|500,969|164,844|7,575|27,526|22,051|

Every role failed by depth 24. A separate checker recomputed the
physical square counts of **every** retained chart. The split and
unsplit role implementations also agreed on every chart. For
$k=0,1,2$ the counts are 11,597, 39,504 and 113,743. At one fixed
interior placement per observed $(n,k)$ pair an alternate search
sorted exterior slots by instantaneous loss. Both orders produced
identical sets of physical completions, with 199 in total across
15 tests. The five-exterior test contributed 104.

## Reproduction

Run here on Linux or WSL with Python 3.10+, GNU C++20 and AVX2.
The first command checks the receipt accounting. The second uses
an empty temporary directory to rebuild the generators, repeat
the controls, regenerate all placements, propagate all roles
and perform the all-chart checks.

~~~sh
python3 -B replay.py
python3 -B replay.py --full
~~~

The initial measured geometry, propagation and all-chart audit
cost 62.42, 3.45 and 22.23 CPU seconds respectively. These figures
exclude compilation, pilot work and advance generation or reuse of
some fixed lists. The [clean replay](cold.json) includes fresh
generation and compilation.

~~~sh
build=$(mktemp -d)
(cd ../../phase89/nine && lean -o "$build/Flat89.olean" Flat89.lean)
LEAN_PATH="$build" lean Single90.lean
~~~

Lean 4.19.0 checks `Single90.placements` and `Single90.paired`
with standard axioms. They formalize the Boolean list counts and
the paired degree bound under explicit optimality and minimality
hypotheses. `Single89.reserve` gives the general cancellation
bound. The physical reduction, full enumeration and propagation
remain computational or mathematical inputs outside these kernel
proofs. Alternate exterior completion is a sampled control.
