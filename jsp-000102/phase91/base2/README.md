# All 60 restored bases for facet 2

Assume the [facet-2 hypotheses](../six2/README.md). The near facet
has counts $(38,40,40,42,42,44,51)$ in the given frame of a
square-free profile-A graph. The [restoration pilot](../restore/README.md)
excludes bases 0 and 4. Here the remaining 58 of the 60 size-303
bases are excluded. Thus none of their 44,460 size-301 children
obtained by dropping two distinguished edges can be the opposite
facet. A two-vertex covering rule excludes **192 additional**
opposites. Combined with [phase 90](../../phase90/even/README.md)
and [the distance-six test](../six2/README.md), this leaves
**56,105** facet-2 opposite classes.

| Distance to all-odd | After distance-six test | Products excluded | Additional exclusions | Remaining |
|---:|---:|---:|---:|---:|
|0|48,608|0|182|48,426|
|2|47,978|44,460|6|3,512|
|4|4,171|0|4|4,167|

These are necessary restrictions. Extendability of the remaining
classes is undecided by these tests.

## Two-vertex transfer

Let $N,F$ be the actual opposite facets and $B$ an all-odd
303-edge base, all in the same frame. Let $U$ be a set of at
most two sites meeting every edge in $B\setminus F$. Any 85
joining sites independent in $N\cap F$ still contain at least
83 sites independent in $N\cap B$, by deleting $U$. Thus every
matching in $N\cap B$ has size at most 45. The converse from
the matching bound to 83 joining sites follows from bipartiteness.
The matching implication is formalized on physical cube edges
in [Join91.coverTwo](../Join91.lean). The two deleted-edge children
are one application. The proof allows extra ordinary edge
differences incident to the two covering sites.

Every base decision here and in the pilot rules out 83 joins
for every near facet satisfying the necessary restrictions on
$N$ in the original profile-A graph. This distinction is important.
The graph formed after replacement need not have profile A.
The programs do not require a particular pair of deleted edges,
and impose no equality between the ordinary edges of $B$ and $F$.

## Complete base decisions

Apply the [chamber and rectangle reduction](../restore/README.md)
to $N$ against each base. Use also the [6+7 hole split](../../phase83/loose/README.md)
in the 38 column, since the six ordinary near counts are even.
Screen the 60 bases in two whole coordinate frames. The second
interchanges the 40 columns on both facets. For each source we
may choose either complete reading, since the near quotas are
unchanged. A cost estimate selects one. This estimate never
restricts the placement domain. The earlier pilot used the
original reading for its two sources. Base 3 also uses the original
reading. Every other credited array belongs to the reading recorded
in [summary.json](summary.json).

[model.py](model.py) reuses completed midpoint-neighbour prices.
The key fixes the midpoint quota, position and placement index,
the neighbour's quota and position, and the required link total.
The outer label and the sorted deficit-zero banks are fixed within
a worker. Incomplete price calculations are not cached. The
midpoint comparison cap is two million. The earlier conservative
suffix bound still applies if that cap is reached. At the
placement stage, pair results are reused across arrays. The start
address of a nonempty span of fixed price in an immutable sorted
vector determines its end. The other placement, the far cut
mask and the required count are also in the key.

[wide.py](wide.py) optionally checks 16 candidate pairs at once.
On each pair it greedily matches the common edges twice, in
forward and reverse left-shore order. Either matching gives a
lower bound on omissions. It is safe to ignore bans when testing
this bound because banning more sites cannot increase the
maximum size of an independent set. The usual pair test
processes candidates passing both bounds. The rearranged input
vectors retain the original address order in every lane.

The first partition of arrays distinguishes maximum chamber
deficit 1 and 2. The large deficit-two batches can then be
subdivided by the position of the unique chamber of deficit
two or split after an allocation failure. Interrupted workers
and unsuccessful allocations receive no credit. In particular
two time-limited runs stopped on sources 20 and 41. Fresh workers
recalculated the pending arrays. The final ledger checks the exact
index set on each source regardless of partition.

## Explicit additional witnesses

[transfer.cpp](transfer.cpp) tries every base translation and
coordinate permutation preserving the paired quotas. On index 2
there are four such permutations, and on index 7 there are 24.
The base has 39 distinguished edges and $F$ has 37. These edges
are disjoint, so $F$ must use a subset of the base's distinguished
edges to admit a two-site cover. Try deleting each pair of base
joins. For every $F$ with the resulting distinguished column, try
all four choices of one endpoint from each omitted edge. Keep
one witness for each successful pair of base and $F$. The search
excludes the product families and distances above four.

Each line of [links2.gz](links2.gz) or [links7.gz](links7.gz)
contains the base index, filtered opposite index, permutation
index in lexicographic order, translation and two covering
vertices. The filtered opposites are enumerated by
`transfer.rows(k)` in parent catalogue order. [transfer.py](transfer.py)
independently transports the full base and checks the edge
inclusion for every reported witness. The two lists have 204
and 149 witnesses. Count a label once, and only if its witness
comes from a base with a completed exclusion. See the
[index-2 tally](total2.json). The [combined tally](totals.json)
also reads [base7](../base7/summary.json), [retry7](../retry7/summary.json)
and [rest7](../rest7/report.json). These three ledgers partition
all 32 index-7 restored bases. With all 23,712 products excluded,
the additional witnesses remove 137, 3 and 6 distinct labels at
distances 0, 2 and 4, respectively. The remaining index-7 counts
are 32,523, 2,978 and 3,465, totalling **38,966**. Run
`python3 -B totals.py` to recompute both tallies.

## Evidence and commands

Use the [earlier prerequisites](../six2/README.md), including
the previous project sources and data. From this directory run

    python3 -B replay.py
    python3 -B transfer.py
    python3 -B totals.py --two

Default replay reads archived prices and decisions, rebuilds the
candidate domain, independently verifies all base parities and
the physical swap, checks both worker hashes and every input
hash, and verifies that every required array has status zero.
The other two commands regenerate both transfer lists and
apply the index-2 exclusions. Additional commands are

    python3 -B replay.py --pilot
    python3 -B control.py
    python3 -B replay.py --full
    python3 -B ../restore/replay.py --full

The pilot repeats base 28. The control repeats both scalar
batches on base 57 with the vector worker. All original
per-array outputs match, across 2,289,757,921 counted steps.
Full replay regenerates both screens and all 168 credited
batches here. The last command recomputes the two earlier
bases. The full base computations ran once. The cold checks
repeated the indicated controls and the complete ledger
verification, without repeating the entire search.

The 58 new sources required 327,366 array decisions with
77,300,003,220 counted steps. The largest array took 576,705,117
steps. None reached its step limit in a credited batch. The 168
workers used 2,307.71 CPU seconds. The seven staged invocations
for 57 sources took 2,548.32 CPU seconds including compilation,
failed attempts and overhead. Base 3 was tested separately in
57.07 worker CPU seconds. Preparation of the two screens and
plans used 108.41 CPU seconds. Peak recorded child RSS was
1,891,252 KiB. Independent ledger verification took 4.27 CPU
seconds, the fresh pilot 23.15 and the vector control 44.39.
Exploratory timings and previous phases are outside these totals.

The placement searches, transfer lists and geometric completeness
are native computational claims. No Lean theorem validates the
whole census or refutation ledger.
