# Excluding the four-site equality pattern

In any hypothetical square-free 683-edge graph of the eight-cube, no three
horizontal distances summing to 30 can have the four-site pattern in
[the equality classification](../lights/NEXT.md). The proof handles all
direction profiles. We use three previous results for such graphs. Their
distance to fully odd square parity is at least 15, they have at least nine
empty squares, and no four physical edges hit every empty square.
The [five-site exclusion](../lights/NEXT.md) supplies a separate computation.
Together only a zero-site tie remains possible. With profile
$(88,85^7)$ such a tie must involve the heavy axis, since the five remaining
columns of an all-odd graph have identical parity. The four-site exclusion
uses no lower bound on the defect count.

## The local enumeration

Normalize the four sites to the square $F=\{0,1,2,3\}$ in binary, and the
three distinguished axes to $5,6,7$. The equality classification gives twelve
edits incident to $F$ and three exterior edits in distinguished directions.
The cuts on the individual colors of $F$ are tied changes of the odd source.
The core comprises the four internal edges and the 24 spokes outside the
square. The edits include every differently colored internal edge and both
nonowner distinguished spokes at each site. For a color with $f$ sites and
$h$ internal edges having an endpoint of that color, choose exactly $2f-h$
more spokes in axes $2,3,4$. This follows by counting half of the boundary of
the color. Since the source is closest, at most half of the boundary edges
of any subset of $F$ can be edited.

The program enumerates all these choices. It uses the square isometries,
relabeling of the three distinguished directions with their colors and
permutation of the three other spoke directions. It checks coverage of
all 81 colorings. The six color strings in binary site order give respectively
17, 5, 4, 1, 1 and 1 representatives. Exterior locations remain arbitrary.

Let $G$ be the target. Switching the source on any subset of $F$ keeps all
square parities odd. The twelve core edits become a set $W$ of varying size.
The three exterior edits are unchanged. Write $t$ for their deletion count,
$r=t+|W\setminus G|$ and $H$ for the switched source. Then
$|H|=683+2r-3-|W|$. Every empty target square meets a deletion, so $r\ge5$,
also for switches that increase distance.

For $q(d)=(d-5)(d-6)/2$ and $Q(X)=\sum_v q(d_X(v))$, one has
$Q(H)=2048-3|H|$, split equally between the vertex parity classes.
In particular $|H|\le682$. For $U=G\cup H$, no square is empty. With
$P$ the full square count and $O$ the number with just two opposite edges,

$$P(U)-O(U)=1+3r+Q(U).$$

Indeed each nonempty square has adjacent-pair count equal to its edge
count minus one, plus its full indicator minus its opposite-only indicator.
Sum and use $\binom d2=q(d)+5d-15$.
The formula for $H$ follows the same way. Each three-edge square contributes
one adjacent pair on each shore, and the degree sums are equal.

Enumerating the target on 28 edges determines all four degrees in both $H$
and $U$. For the central square and 24 lateral squares through an
internal edge, it also determines all four edge states. A lateral square has
three core edges. Its fourth is parallel to an internal edge, cannot be
edited, and is fixed by odd parity. We compute $P-O$ exactly there,
enforcing square freedom of $G$ and oddness of $H$.

A remaining square that meets $F$ has two spokes at one site. A full
union square must have a deletion (to avoid a full target) and an odd
number of additions (to complete the odd source). In the absence of
exterior edits, a full square of this kind requires a mixed pair of edited
spokes. An exterior edit lies on at most one square meeting $F$. Indeed
its direction is transverse to $F$, the closer endpoint must be at
distance one from $F$, and then its neighbor in $F$ is unique.
Thus at most three extra full squares can occur there. Away from $F$,
there are at most $t(3-t)$ full squares, since each contains a mixed pair
of exterior edits and two cube edges lie together in at most one square.

Compare these bounds with $1+3r+\sum_{x\in F}q(d_U(x))$, and also
bound the partial source charges on each shore by $(2048-3|H|)/2$.
The native verifier tests all 16 switches, including those that increase
distance. To accelerate enumeration, first bound full squares using just
the deletion patterns on two twelve-edit core sets, chosen to have small
intersection. Only patterns agreeing on the intersection are joined.
Every remaining target bit is then ranged freely. The empty deletion
pattern cannot occur on a core since $t\le3<5$. All 1,246 survivors
are monochromatic.

## Simultaneous charges

Use the original source and the one switched on all of $F$. Their core
edit sets partition the spokes, with no internal edits. In each gauge
let the deficit be the required partial degree bound less the exact central
and lateral $P-O$ and the mixed-spoke count. The sum of deficits is at most

$$3+t+2t(3-t).$$

In fact a two-spoke square containing just one exterior addition can
be full in at most one gauge. It must use a deleted spoke missing in
$G$, which remains missing in the union of the other gauge. A lone
exterior deletion can pay twice. A square with two exterior edits
contributes at most two, already covered by charging each addition one
and each deletion two. Squares away from $F$ have the earlier bound
in each gauge.

Only 144 rows pass, all on board 11. Both deficits are four and $t=1$.
All aggregate bounds are therefore equalities. In particular both
exterior mixed pairs produce distinct full union squares away from $F$.
The shared exterior deletion also has to pay its two units on a
two-spoke square. These three squares are nonempty in $G$, since
a full union square contains at least one addition. Thus the shared
deletion hits at most four empty squares.

Every other empty square must contain a missing spoke from each gauge.
On board 11 the spoke partition is the same at all sites, and each
site has exactly one missing spoke in each part. Only the four pairs
at individual sites are possible. The program additionally counts the
squares meeting both deletion sets directly. The total is at most eight
empty squares, a contradiction.

## Reproduction and limits

Run `python3 -B replay.py` in this directory on Linux or WSL with Python
3.10+ and a C++20 compiler. The observed replay including compilation took
2.07 CPU seconds and 2.94 elapsed seconds, peak 103,740 KiB. The script
compares the full receipt, including a digest of the intermediate 1,246
target words. It does not reprove the cited lower bounds or the equality
classification. This is a native finite argument, without a Lean certificate.
No external dataset, GPU, SAT solver or network connection is required.
