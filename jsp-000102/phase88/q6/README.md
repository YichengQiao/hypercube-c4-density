# Excluding spectrum 6 at a 297-edge facet

A square-free subgraph of the eight-cube with directional counts
$(88,85,85,85,85,85,85,85)$ cannot have a facet normal to an
85-edge direction with counts
\[
(38,40,41,42,42,43,51)
\]
in which the last entry is in the distinguished, 88-edge direction.
The conclusion is restricted to this profile and facet type.

Equivalently, two square-free seven-cube graphs with these and
the complementary directional counts $(47,45,44,43,43,42,37)$,
respectively, have at least 44 disjoint common edges in every
relative placement that respects the quotas. Indeed, by Kőnig's
theorem a smaller maximum matching in the common bipartite graph
would allow 85 independent sites for joining the two facets. The
resulting eight-cube graph has no square, since a square across
the cut would require a common edge with both endpoints joined.
Conversely, any extension uses an independent set of 85 sites.

## Coverage

The [opposite-facet census](../../phase84/spectrum/REVERSE.md)
covers all 281 far graphs up to a simultaneous coordinate isometry
of both facets and their join. Read entry 6 of the exact atlas in
file order and keep all near placements in the resulting frame.
In [components.py](components.py) two labels are linked when their
physical edge sets have symmetric difference of size at most four.
Take connected components in order of least label. Replace the far
edges of a component by the intersection of its members. This drops
constraints, so rejection of the common graph suffices for every
member. The distance threshold affects efficiency only.

Cut by the near directions of sizes 38 and 40, with the 38 bit
varying fastest. The [chamber theorem](../../phase82/forty/TIGHT.md)
gives two to four missing distinguished edges in each near five-cube
chamber, hence at least five and at most eight on each side of the
38 cut. The four chamber capacities for ordinary edges are $36+2h$
at $h$ holes. They sum to 170. The actual total is 168, leaving
either two unit gaps or a single gap of two. Ordered quotas across
the chambers sum to $(41,42,42,43,51)$.

Use the [slot enumeration and matching bounds](../../phase85/q5/README.md)
for all near chambers at gaps zero through two. At each hole
configuration, the enumeration assigns multiplicities to ordinary
slots, with two copies allowed only at a hole endpoint. It distributes
all losses and assigns the single copies to sheets subject to square
avoidance. Restore all marked isometries, including sheet exchange,
when forming ordered physical placements. Reuse the quota-only
link and high-prism tables and calculate missing link bounds.
The upper bound on links between two placed chambers is 32 minus
their common graph's matching number.

There are 108 far components. In every component at least one common
chamber differs from the corresponding chamber of every individual
member. Therefore **recalculate each outer matching price on the common
graph**, including the high-prism stopping bound. This gives 432
physical and 305 normalized far chambers. [physical6.py](physical6.py)
decodes the endpoints independently, verifies the 672 squares of
each far graph, the common graph inclusions, the chamber and link
masks and each price-chart isometry. A common chamber has at least
44 edges and a feasible near chamber has at least 52. Among only
80 slots the overlap is nonempty. Hence zero can denote an unused
quota in the placement generator.

There are 24,424 ordered near quota arrays after applying the link
bounds. The four independent outer prices must sum to at most
$128-85=43$. This leaves 1,481,964 component–array pairs. Comparing
adjacent gap-zero chamber placements reduces this to 994,923.
The sieve returns conservative lower bounds if a probe is capped.

## Physical decisions

The [earlier search](../../phase86/batch/README.md) enumerates the
four chamber placements, then tests four sets of outer joins and
four sets of near links. Each set is independent in its own common
graph. The outer sets total 85, and the parallel pairs of near links
total 38 and 40. At a selected far link, the two outer joins and the
near link cannot all be used. Nor can all four near links be used
at a single site. These conditions cover every remaining square.
Maximum matching bounds the available sites after bans. At a tight
bound, any site exposable by a maximum matching is compulsory, since
all omissions already cover the matched edges. To break a forbidden
triple or quadruple, branch on banning each of its noncompulsory
members in turn. A cap never certifies rejection.

[pay.inc](pay.inc) reuses a necessary lower bound on the two
outer omission counts for a pair of gap-zero chambers. Starting
at the sum of the separate minima, try budgets $z$ in order.
For all placements with matching losses summing to at most $z$,
require link capacity at least the target minus the opposite link's
upper bound. When the sum equals $z$, forbid links on far edges
having compulsory outer joins at both ends. A passing placement or
an interrupted search leaves $z$ as a lower bound. Cache by link,
ordered chamber quotas and required link count. The banks retain
every placement allowed by the initial bounds of any row in the
batch. Subtract the pair lower bound and the other minimum from 43
to bound a chamber outside the pair. At the four prescribed costs,
even assigning all spare omissions to that pair must cover its lower
bound. The bounds of overlapping pairs are never added.

For a gap-two chamber the other three form a path. At a fixed
midpoint placement, lower-bound its neighbors separately. If a
neighbor's minimum can never satisfy the compulsory-site test,
the path with the remaining chamber needs at least one additional
unit of slack. If the probe stops, the current midpoint score and
the two unconditional minima give an upper bound on the remaining
chamber's budget over all untested midpoints, since scores are
sorted. [bands.py](bands.py) takes the maximum of this bound and
the bound from completed midpoints. Its integer bucket sort retains
duplicates at positive gaps. It changes the order of placements
without discarding any.

## Outcome and checks

All 994,923 pairs have a completed rejection. The [ledger](verified.json)
records 153 worker invocations, 49,662,431,773 counted search steps
and 97,134,041 visits to a quadruple of placements. These totals
include 335 capped attempts, each followed by a rejection. No row
returned a potential completion. Reports of interrupted jobs in the
execution logs concern temporary resource limits. Only successful
invocations enter the ledger. Peak reported memory was 1,919,056 KiB.
The sum of rounded CPU times in the 153 records was 2,586.884 seconds,
excluding compilation, interrupted jobs, preprocessing and checks.

The unmodified phase 86 placement code separately rejected every
previously capped row and 16 further difficult gap-two rows. This
compares implementations of the same search, with the later pair
price, bucket ordering and placement optimizations disabled.
The [first 348 cases](compare.txt) and [last three](late.txt) took
26.951 and 15.187 CPU seconds, respectively. The original staged
search covered every pair once to completion. A second complete
decision run was not performed.

## Reproduction

Use Linux or WSL, Python 3.11 or later with assertions enabled,
GCC C++20 and an AVX2/BMI2 processor. Run from this directory.

    python3 -B verify6.py
    python3 -B verify6.py --sieve
    python3 -B verify6.py --prices
    python3 -B control.py
    python3 -B late.py
    python3 -B verify6.py --full

The first command checks [inherited inputs](dependencies.json),
far physical charts, array numbering, input and source digests,
status rows, retries and complete coverage. The second also
recomputes the shared-placement sieve. The third regenerates the
prices and sieve. The next two reproduce the scalar controls.
The last regenerates the
new prices, sieve and every recorded physical decision, comparing
worker counters as well as outcomes. A subset can be replayed by
passing its component numbers to the following command.

    python3 -B run6.py 67 58

The [short check](summary.txt) took 5.436 CPU seconds. The
[price and sieve rebuild](cold.txt) took 114.046 CPU seconds in
an empty temporary directory. A [worker replay](sample.txt)
reproduced all 2,204 rows in group 2, including the counters.

The archived observations are native computational evidence.
The completeness of the inherited censuses, the upstream capacity
theorems and the translation to the search are outside the Lean
kernel. Recomputing these dependencies is a separate task.
