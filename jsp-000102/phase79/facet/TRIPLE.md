# Three columns of size 38 are impossible at 246

Let an eight-dimensional square-free graph have counts $(88,85^7)$ and write $h$ for the 88-axis. Fix either side of a cut along one of the 85-axes. If this facet has 51 designated edges (parallel to $h$) and 246 other edges, **at most two of its six ordinary columns can have size 38**.

This short argument is independent of the 247-edge matching sweep. It uses the finite catalogues and upper bounds specified below. “Hole” means an omitted $h$-edge.

## Three marked cuts

The opposite side has 264 ordinary edges, so both six-cube sheets normal to $h$ have 132, the upper bound. Subtract their two spectra coordinatewise from 85, allowing all relative permutations. If three or more entries equal 38, the only list is $(38,38,38,44,44,44)$. Call its first three directions low.

Cut the given facet along any two low directions. The four resulting five-cube chambers contain 13 holes in total and 170 ordinary edges along the four uncut directions. For $k$ holes the ordinary capacity is at most
\[
 D(k)=\min(32+4k,40+k-(k\bmod 2),48).
\]
There are 32 four-cube slots. Taking both copies requires a hole at one of the two endpoints. Each hole has only four incident slots. Also the chamber has $16-k$ designated edges and at most 56 edges. At 56 all columns are even. The two ordinary sheets each have at most 24. These give the three bounds. In particular each ordinary column has at most $8+k$.

Only $(2,3,4,4)$ and $(3,3,3,4)$ holes, up to order, allow 170 ordinary edges. In either case all four bounds must be attained. At $k=2$ this means four counts of 10. At $k=4$ it means a 56-edge graph with even counts. At $k=3$ the four counts sum to 42 and are each at most 11, so at least two are odd. Since the four totals are all even, exactly one three-hole chamber is impossible. Hence every pair of low cuts has chamber counts $(3,3,3,4)$.

Orient each low cut to put its seven-hole side at bit 1. Then the unique four-hole chamber in any pair has bits 11. Each high direction has 44 edges, and the three chambers with three holes contribute at most 33. Its count in the four-hole chamber is therefore even and at least 11, hence 12. The remaining low column has $44-3\cdot12=8$ edges there.

## Pinning down the eight four-cubes

Cut along all three low axes. If the 000 chamber has $t$ holes, the pairwise hole counts just proved give $3-t,t,4-t$ at weights one, two and three, respectively. In each 11 chamber from a pair, the two four-cubes obtained by the last low cut have 36 edges along the three high axes. Each has at most 18 by the three-cube bound 9 on each sheet. Requiring 18 on 12 slots forces at least two holes by the same slot argument. So each contains two holes, giving $t=2$. In particular the weight-two and weight-three chambers attain 18.

Let the deficits in the high columns summed within 000 and the three singleton chambers be $x_0,x_1,x_2,x_3$, relative to capacities $18,15,15,15$. The latter use the slot bound $12+3$ for a single hole. Since the high counts sum to 132, these nonnegative deficits sum to 3.

Fix the low axis $s$ at bit 1. There are 25 designated edges, $15-x_s+3\cdot18$ high edges, and $9+x_s+8$ edges in **each** remaining low direction. Indeed that direction joins the singleton to a weight-two chamber inside a tight three-hole chamber, hence has $42-(15-x_s)-18=9+x_s$ edges there. Its other joins are in the tight four-hole chamber. Thus this six-cube has $128+x_s$ edges. The facet contains $51+246=297$ edges, 38 crossing this cut, so the opposite six-cube has $131-x_s$. Its designated count is 26. The 131-edge catalogue has no column that large. Hence $x_s\ge1$ for every $s$, forcing $x_0=0$ and all three $x_s=1$.

The 000 chamber also attains 18. In every such two-hole chamber all six slots incident to holes must be doubled, since the excess on 12 slots is six. Adjacent holes give at most five slots. Distance two would double the entire square with those holes as opposite corners. The holes must therefore be antipodal in their three-cube of positions. Each high column in such a chamber has six edges, by the one-column limit $4+2$ and equality in the total. Similarly the singleton chamber has counts $(4,5,5)$ up to order, by the bound $4+1$ and total 14.

## Contradiction on one six-cube

On setting bit $s$ to 1, each remaining low count is 18, and the three high counts are $(22,23,23)$ up to order. On setting it to 0 the counts are therefore $(20,20,21,21,22,26)$ including the designated column. Its two count-20 axes cut the hole positions into two singleton and two double chambers. **Both** double chambers must have antipodal pairs. Yet in every one of the 35 six-cube representatives of this spectrum the distances of the two pairs are **2 and 3**. This unordered property is invariant under all coordinate permutations and reflections. The contradiction proves the assertion.

## Independent small replay

Run `python3 -B triple.py`. It reads the [five-cube catalogue](../../phase63/nextfaces/high-five.json), [131 and 132 atlases](../../phase64/census), and the [minimum-20 sector at 130](../../phase73/atlas/u20.gz). An independent check of the marked-26 catalogue is in [phase 74](../../phase74/direct/README.md). The routine checks the needed spectra, hole counts and actual positions. It rewrites the hole addresses with the two count-20 axes at bits 0 and 1. It compares the exact 35 words to both [the receipt](triple.json) and [the Lean source](Triple79.lean). The native check took 0.48 CPU seconds here.

`lean -j 1 Triple79.lean` uses only Std in Lean 4.19.0. It finished in 1.09 wall seconds. `Triple79.finite` checks the 35 projected masks without axioms, `Triple79.excludes` rules out two antipodal pairs conditional on membership, and `Triple79.deficits` checks the integer deficit inference. These results do not formalize the physical reduction, the atlas projection or atlas completeness. The complete result above combines a written proof with these finite checks.
