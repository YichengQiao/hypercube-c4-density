# Excluding the facet with two counts of 40 and two of 43

A square-free subgraph of the eight-cube with directional counts
$88,85,85,85,85,85,85,85$ has no facet normal to an 85-edge direction
whose counts are
$$
(38,40,40,42,43,43,51),
$$
where 51 is in the distinguished 88-edge direction. Equivalently,
under any relative placement respecting these and the complementary
counts $(47,45,45,43,42,42,37)$, two square-free seven-cube graphs
have at least 44 disjoint common edges. Indeed, a smaller matching
number would allow 85 independent sites in their common bipartite
graph by Kőnig's theorem. Joining at those sites builds precisely the
forbidden graph. The proof is computer-assisted. The conclusion
concerns one spectrum of profile A.

## From a graph to two arrays

Use the [stage-84 far census](../../phase84/spectrum/REVERSE.md),
index 3. Index each of its 99 completions in file order. A simultaneous
isometry of the two facets and the joins places the far facet in this
list. All near graphs in that frame are allowed. Group the far words
by connected components, linking labels at Hamming distance at most
four. The 33 groups are in order of least label. Within a group
impose only the edges common to every member, a relaxation of the
square constraints. **Recompute** the matching prices of the common
chambers. In each group and each view, some common chamber is
different from every member's corresponding chamber. A minimum of
individual member prices need not bound its true price.

Let $x$ denote the 38 direction, $y,z$ the two 40 directions.
Use the cuts $(x,y)$ and $(x,z)$ in that order, with $x$ the low bit.
In either view the [chamber restriction](../../phase82/forty/TIGHT.md)
gives two to four distinguished holes in each five-cube chamber.
The chamber ordinary edge counts are at most $36+2h$ for $h$ holes.
These bounds total 170, and the ordinary count remaining after the
cuts is 168. Thus the gaps total two. The quota vectors for the four
chambers sum to $(40,42,43,43,51)$. In either view the first entry
counts the other 40 direction.

The [local price procedure](../../phase85/q5/README.md) allows
all chamber isometries fixing the distinguished direction. It computes
join bounds for adjacent chambers by matching and uses the six-cube
capacities and high-prism atlases for valid early stops. Reuse the
quota-only tables and compute the missing link prices with
[prep.py](../q1/prep.py). For outer joins use the actual group
intersection in each view. The computations give 17,132 arrays per
view, 264 physical far chambers and 218 distinct normalized charts.
[physical.py](physical.py) uses physical endpoints to verify the two
views, all link masks and every normalizing permutation and translation.
Each common far chamber contains at least 47 edges, and each near one
at least 52 out of 80 slots. A feasible chamber's matching cost is
positive, so zero can safely mark unused quotas.

## Compatibility of the two views

Within each side of $x$, the sums in the four mutually visible
directions must agree. The count of $y$ read in the second view
must satisfy the link cap of the first, and conversely for $z$.
The two six-cubes on the sides of $x$ have a total of
$297-38=259$ edges. Exactly one has at least 130. Temporarily
require it to be at $x=0$.

On this side require both projections to occur in a single member
of the [130](../../phase73/atlas/), [131 or 132](../../phase64/censuscheck/)
census. For every direction other than $y,z$ keep its ordered four
counts on the sides of $y$ and of $z$, then sort the four tuples
jointly. Keep the counts of $y$ on the sides of $z$ and vice versa
separately. The prism has at least 24 distinguished edges, so graphs
with every direction smaller can be skipped. The test permits arbitrary
assignments of the remaining directions. It indexes all ordered pairs
of projection axes and all four sign choices. Require the same test
on the other prism only when it has 129 edges and 26 distinguished
edges, using the [marked census](../../phase74/near129/).

| Test | Ordered pairs with the high side at zero |
|---|---:|
| Agreements and link caps | 1,475,556 |
| Large prism | 970,484 |
| Applicable 129 prism | 885,636 |

[audit.cpp](audit.cpp) independently enumerates all $17,132^2$
array pairs, counts edges from their physical lower endpoints for
each candidate prism and compares the final set element by element.
This checks the projection programs on the supplied atlases. It does
not prove their original completeness.

**Restore both orientations of $x$ before testing any fixed far
group.** Each side of $x$ must pay at least the larger of its two
outer omission bounds, since both readings cover the same 64 sites.
The sum must be at most $128-85=43$. For the group choose a single
view by an estimate of work. Every pair passing these tests supplies
its array for that view. For either side of $x$, the largest join
count among the retained partners is a valid link upper bound.
This gives 257,754 group-array decisions. The partner giving one
maximum may differ from the partner giving the other.

## Physical decisions

Use the [stage-86 rectangle search](../../phase86/batch/README.md).
Generate the four ordered chamber placements up to the omission
budget. A join is independent in the corresponding common graph.
The three aggregate quotas are 85, 38 and 40. Branch over every
possible omitted entry in a forbidden rectangle. At zero aggregate
slack, any site exposed by a maximum matching is compulsory.
Positive slack allows its omission. All groups failed already with
their common graph, so no coherent marking was needed.

The three worker variants implement the same placement and decision
rules. In the base variant, taking the larger of the actual chamber
cost and the table minimum leaves the cost unchanged. The accelerated
variant checks two greedy matchings with AVX2 before the ordinary
matching test. Translating the far graph has the same relative
effect as translating the near graph, since translations are
involutions. A greedy matching above the omission budget proves
failure. Permuted edge sets are unions of their separately permuted
bytes. These small images and the sorted gap-two bank are reused
in a fresh temporary directory. The fast checks preserve the sorted
bank and the subsequent search order.

The [ledger](verified.json) contains 76 sealed shards, 4,507,479,995
counted steps, 2,500,453 completed tuples and zero open rows. These
counters include the 18 initially capped rows. All 18 were subsequently
excluded. Two failed allocations contributed no decisions. Their
smaller replacement shards have explicit input IDs. The seven completed
driver invocations took 1,095.045 CPU seconds including preparation,
compilation and failed allocations. Sealed workers used 997.146 CPU
seconds, summing individually rounded milliseconds. Peak reported
child RSS was 1,805,232 KiB, a process high-water mark that can
include a preceding allocation attempt. The separate price computation
took 77.082 CPU seconds.

## Reproduction

Use Linux or WSL, Python 3.11 or later with NumPy, GCC C++20 and
a processor with AVX2 and BMI2. Run in this directory with Python
assertions enabled. The default check takes about 13 CPU seconds.

    python3 -B verify.py

This checks the [dependencies](dependencies.json), physical far
charts, projections by both implementations, decisions, ordered
inputs, source digests, retries and complete coverage. It uses the
stored prices and status rows. To recalculate prices and every
decision, use either of the following commands.

    python3 -B verify.py --full
    python3 -B verify.py --full --scalar

Both check the original source digests and compare numerical inputs,
bank and step counters and outputs. They use a single equivalent
implementation throughout. The second disables the new AVX2
placement filter and caches. Here the original search ran in stages.
The short check ran from an empty temporary directory. A separate
[control](control.json) changed implementations on 16,558 rows
including every cap retry, reproducing the full bank and row counters
in 71.061 CPU seconds with projection inputs prepared.

    python3 -B control.py

Neither control nor summary is a second full physical search. The
earlier theorem inputs, finite census completeness, native worker
execution and connection of these programs to the mathematical
model are outside the Lean kernel. There is no step that infers
global infeasibility of a 683-edge graph from this single spectrum.
