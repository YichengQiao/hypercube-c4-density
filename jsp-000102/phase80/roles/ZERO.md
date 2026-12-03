# Concentration of a shortest repair on three axes

Working note for the eight-cube. Assume a square-free graph of 683 edges with a
closest fully odd source at distance 15. Assume all 15 edits are on a set
$J$ of three axes. Then the horizontal costs on the five axes outside $J$
sum to at least 65. This conclusion uses the earlier $D\ge53$ result and
the definition of a horizontal cost as the minimum number of edge changes
to make both horizontal shores fully odd. It requires no profile assumption.

For a savings $b=15-d_l\ge2$ on an untouched axis $l$, take the two
smaller pivot sets in its shores, with union $S$, total size $t$, and total
number $e$ of internal horizontal edges. These sets exist since two
labellings of identical square parity differ by a cut. If $a$ edits lie on
their horizontal boundaries, $b=2a-7t+2e$. The boundaries have size at most
$30-b$. By the cube edge isoperimetric table in
[the preceding classification](../../phase79/lights/NEXT.md) this forces
$t\le6$ for $b=2$, and $t\le5$ for $b\ge3$. In detail each shore's
minority set has size at most six because for $u=7,\ldots,64$ the
boundary lower bound exceeds 28. For sizes through six, the bound is
at least $14u/3$. Also $a\le\min(3t,15)$ since there are only three
edited axes, and $e\le E(t)$ where
$(E(0),\ldots,E(6))=(0,0,1,2,4,5,7)$.

Thus a saving of at least three requires one of

* $t=4,e=4,a=12$,
* $t=5,e=4,a=15$,
* $t=5,e=5,a=15$,
* $t=5,e=5,a=14$.

The four-site case gives a square with all three outgoing edits at each
site. None of the square axes belongs to $J$. This is board 11 of
[the core exclusion](../../phase79/general/README.md) after permuting
transverse directions. The proof there uses only that the three
exterior edits are transverse to the square and do not touch its sites.
The same exclusion applies even if there is no colored tie on the square.

When $t=5,a=15$ all sites have all three exits. The sum of
$\lfloor\#\text{edits}/2\rfloor$ over squares is at most
$(105-53)/2=26$. Count three pairs of exits at each site and three
parallel pairs across each of the $e$ interior edges. These are distinct
squares. For the parallel pairs, an interior edge must be transverse to
$J$ and the opposite translated edge is then also unedited.
For the exit pairs, two different sites could count the same square
only at opposite vertices in a plane of $J$, with four edited edges.
Such a square has budget two and counts both pairs without loss.
Thus the budget is at least $15+3e\ge27$.

The only remaining case has saving three, $e=5$ and 14 exits. Its five
sites are a square with a pendant, all in one $l$-level. Indeed the
horizontal graph is connected and contains a square, by bipartiteness
and the induced-edge bound. No interior edge is along $J$, since that
would consume two of the fifteen available incidence slots. Consequently
all sites have identical $J$ coordinates. Two such sets must share at
least 13 of their boundary edits. Different $J$ coordinate values would
allow at most five shared edits (only one direction could join the
two slices). In the same slice each shared exit uses a common site,
so the two five-site sets are identical. As their span uses three
directions outside $J$, at most two untouched axes can cost 12.

For either square axis $m$, a saving of two would need an even $t$.
Size two cannot suffice. Size four requires $e\ge3$ and $a\ge11$.
The horizontal set is connected and all interior edges are transverse
to $J$. Its exits must overlap at least ten of the fourteen above.
Hence its slice is the same and all four sites lie among the five.
This is impossible since each $m$-level has at most three of them.
Size six requires $e=7$ and $a=15$. The horizontal set must again be
connected by the induced-edge bound, so all boundary edits have the
same $m$-level, contrary to the fourteen exits occupying both levels.

If no untouched axis costs 12, all five cost at least 13. Otherwise the
two square axes cost at least 14 and the others cost at least 12, 12 and
13 in ascending order. Both cases give at least 65. A triple tying at
30 therefore forces total horizontal cost at least 95, by the four-
and five-site exclusions. This paper argument has no Lean binding.
