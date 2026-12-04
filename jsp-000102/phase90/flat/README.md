# A flat shortest repair at minimum incidence thirteen

Let $G$ be a square-free 683-edge graph of the eight-cube, with 57
even squares, at Hamming distance 15 from the labellings that give
every square odd occupancy. Assume the minimum number of even squares
using any one direction is 13. Then every shortest repair uses every
minimizing direction. This exclusion uses no directional edge quotas.

## Reduction to one shared slot

Suppose some shortest repair avoids some minimizing direction. Among
all such choices minimize the pair $(m,a)$ lexicographically, where
$m$ is the length on the smaller facet and $a$ its even-square count.
Use direction 7 and put that facet below. For the set $P$ of crossing
defect slots, copying any facet repair $U$ to $U\triangle P$ on the
opposite facet gives a full repair of size $13+2|U\setminus P|$.
The six square parities on each three-cube sum to zero modulo two.
This proves the copying claim and shows each facet needs at least
one edit. Any one-edit facet repair on a minimizing direction gives
a shortest flat repair.

The two sizes are $m,15-m$, the horizontal defect counts are $a,44-a$,
and the two words share exactly one slot. For $m=1$, $a=6$.
For $2\le m\le7$ take all even $a$ from
$\max(0,6m-m(m-1))$ through $6m-2$. Two edges share at most
one square, giving the lower bound. For the upper bound use
[positive loss](../../phase85/zero/README.md) for **every** shortest
repair. An edge with no incident horizontal square of positive even
edit multiplicity must occupy the shared slot. At $a=6m$ every edit
would need this slot.

## Generating the facets

Use the [minimum-loss recursion and cut tests](../../phase89/nine/README.md).
For length $L$ with $b$ horizontal defects the cancellation
$c=3L-b/2$ counts $\lfloor n_F/2\rfloor$ on each square of edit
multiplicity $n_F$. Removing an edge reduces $c$ by its loss,
the number of incident squares with positive even multiplicity.
The sum of losses is $2c-2t$, with $t$ the number of triples.
Reverse a chain deleting a minimum each time, allowing all ties.
The generator applies the degree-four star and adjacent-star
restrictions from the full eight-cube to both facets and all prefixes.

Only $L=14$ uses the following extra restrictions. Here $b=38$,
$c=23$, and the smaller facet consists of the common edit.

### Three deletions

Some chain has scores at least $20,18,16$ at lengths $13,12,11$.
If the first minimum is at most two, the score at 13 is at least
21. At equality use the [red-pair argument](../../phase89/eleven/README.md).
Above 21 the ordinary recurrence suffices.

Otherwise the minimum is three and $t\le2$. Pair the edits disjointly
on each square of positive even multiplicity. This gives a simple
graph with the losses as degrees. Colour its $r$ degree-three
vertices red and mark every edit on a triple. Then $r\ge10+2t$ and
at most $3t$ vertices are marked. Of the $3r$ directed links from
red vertices, at most $46-2t-3r$ end outside red and at most $9t$
end at marked red vertices. The remaining count exceeds $r$.
Some red vertex $x$ therefore has two unmarked red neighbours $y,z$
paired with it on distinct squares. Delete $x$ first. Both $y,z$
now have loss two, a minimum since distinct edits share at most one
square. Delete $y$. Any square shared with $z$ originally had even
multiplicity, and cannot contain $x$ since the two pairing squares
are distinct. Thus the loss of $z$ cannot rise, and the third
minimum is at most two.

### Restrictions on prefixes

A length-13 prefix of score 20 or a length-12 prefix of score 18
lies in a word with minimum loss three, either $(L,c)=(14,23)$
or $(13,21)$. Indeed a score of 18 after starting the second step
at 21 requires loss three, and starting at 22 or more gives at
least 19. In either containing word the number $s_e$ of incident
squares shared with other edits is at least three for every edit.
Hence

$$
 \sum_e (s_e-3)_+ = 2c+t-3L\le6.
$$

The same upper bound holds in a prefix by monotonicity. At prefix
size $i$ each present $s_e$ also satisfies $s_e+14-i\ge3$, since
each new edit can supply at most one shared square through $e$.

For direction $j$ in the large facet write $u_j$ for its edit count
and $c_j$ for the cancellation on squares using it. Let $h_j=c_j-3u_j$.
At completion, with $v_j$ indicating the direction of the one small
edit, the full directional incidence equals

$$
 (14+5u_j-2c_j)+(1+5v_j)+(u_j-v_j)
 =15-2h_j+4v_j .
$$

Thus $h_j\le1$ except that one axis may have $h_j\le3$.
A new edit can lower $h_j$ only on its own axis and by at most
three. Sum $\lceil(h_j-1)_+/3\rceil$ over prefix directions and allow
a saving of one if some $h_j>1$ is not congruent to 1 modulo 3.
This lower bound on additional edits cannot exceed $14-i$.
The test starts at $i=10$.

## Placement and rejection

Try every possible common slot of the streamed word, moving it to
edge zero. On the indexed word try every possible shared slot and
all $2\cdot6!$ motions fixing the resulting unordered edge. This
covers every relative placement. A mandatory slot from the positive
loss test restricts the choices. Require intersection size exactly
one. The preliminary test adds horizontal defect incidences and
edit counts by direction, subtracting two on the root axis.
Offset 115 in each byte tests the threshold 13 via the high bit.
The two facets have just 44 defects and 15 edits, so carries are
impossible. Fresh integer stamps distinguish successive placements.

Use [the earlier switch, copying and physical density tests](../../phase89/nine/README.md)
with 13 crossing defects. On another minimizing direction a one-edit
restriction takes precedence if $m>1$. Copying a restriction directly
or after toggling a seven-cube star either shortens the word when
there is no edit outside $P$, or allows transfer with exactly one
such edit if the resulting pair is smaller. Incomplete searches for
transfers only leave extra cases. The density tests invoke earlier
results including the distance floor 15, exclusion of four-edge
transversals of the empty squares and the fully odd source bounds.
They examine all possible roles with five through seven deletions
from that source. The [role filters](../../phase87/filters/README.md)
and [propagation](../../phase80/connected/README.md) are computational
inputs. An undecided depth-limited search would remain open.

## Result and checks

| Smaller length | Processed charts | Roles reaching propagation |
|---:|---:|---:|
|1|206,826|22,831|
|2|25,081|761|
|3|54,219|643|
|4|86,802|1,602|
|5|20,595|709|
|6|13,645|75|
|7|9,140|675|
|Total|416,308|27,296|

Across 57 parameter groups and 36 nonempty blocks, 8,939 charts
reached propagation. All roles closed in 56,112 nodes at the first
depth limit. Counts can include isometric duplicates. Each
retained chart is independently read on the 1,792 physical squares.
The [fresh full replay](cold.txt) also checks all 600,321 proposals
before identifying equal signatures. It transports the edited edges
under the announced signed coordinate permutation, recomputes their
square parities and checks the entire 57-square key.

Run from here on Linux or WSL with Python 3 and g++ supporting C++20
and the previous project sources in their usual relative directories.

    python3 -B audit.py --summary
    python3 -B replay.py
    python3 -B audit.py
    python3 -B checks.py
    python3 -B validate.py

The first command reads the recorded tables. Full replay regenerates
the banks, geometry and decisions in a temporary directory. It took
149.18 CPU seconds with peak child RSS 472,612 KiB. The separate
[audit](audit.json) reran four small groups and compared three role
implementations on 1,047 charts in 21.29 CPU seconds. The
[placement control](checks.json) compared 9,646 literal words with
a separate engine and a second time under permuted coordinates,
translation by 93 and reversed input order. It took 5.44 CPU seconds
with existing banks. The command above regenerates those banks,
including the length-14 bank that took 85.84 CPU seconds alone.
The [transfer control](validate.json) explicitly reconstructed
29,332 direct copies and 9,307 star-modified copies in 4.67 CPU seconds.
These controls share the facet generator.

## Lean scope

Use Lean 4.19.0.

    build=$(mktemp -d)
    (cd ../../phase89/nine && lean -o "$build/Flat89.olean" Flat89.lean)
    LEAN_PATH="$build" lean Flat90.lean

In [Flat90.lean](Flat90.lean), `Flat90.transfer` proves the copying
arithmetic on Boolean lists. `Flat90.redFork` proves that a loss-three
row sends at least two units to unmarked loss-three columns, assuming
the row and column totals and the bound on marks. The pairing graph
above gives distinct neighbours. Both theorems print only propext,
Classical.choice and Quot.sound. The pairing construction, physical
copying, completeness of enumeration and the density exclusion
remain outside these Lean theorems.
