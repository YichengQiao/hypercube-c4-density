# Two facet spectra without a 40-edge column

**Both spectra are impossible.** In the specified 297-edge facet with a
38-edge column this leaves the two all-even ordinary spectra, using the
earlier exclusions. Existence of a 683-edge graph remains undecided.

Consider a square-free eight-cube of profile $(88,85^7)$ cut perpendicular to an 85 direction. On one facet suppose the distinguished column has 51 edges and the other columns total 246. This folder tests the following two ordered patterns using integer enumeration.

| Index | Six ordinary columns | Opposite facets | Prism quota pairs | Oriented inputs |
|---|---|---:|---:|---:|
|8|38,41,41,41,42,43|161|259|83,398|
|9|38,41,41,42,42,42|91|299|54,418|

The opposite column totals are the complements to 85 and 88. The [previous comparison](../../phase84/spectrum/REVERSE.md) enumerates every possible opposite facet up to the symmetries of the ordered quotas. Fix one such representative and allow all near graphs in this coordinate frame. The fixed facet has 47 edges along the 38 direction and 37 distinguished edges. There is no parity requirement on a square and no periodicity assumption. The computed outcome is given in [summary8.json](summary8.json) and [summary9.json](summary9.json). The Lean module [Facet89](../Facet89.lean) checks the two lists of opposite column totals and gives a conditional implication from complete coverage and exclusion. This folder supplies native computational evidence for the latter. The enumerations, inherited catalogues and program execution are external to the Lean kernel.

## The small cuts

Cut both facets again along the 38 direction. The [prior split theorem](../../phase84/spectrum/README.md) leaves either 5 and 8 or 6 and 7 missing distinguished sites in the two near six-cubes. Try both orders relative to the fixed far facet. The five ordinary totals add to 208. The [six-cube capacity](../../phase69/quarter/README.md) leaves the six splits in the table below. Each has exactly one prism with at least 130 edges including the distinguished column.

| Holes | Ordinary totals | Quota pairs in 8 | Quota pairs in 9 |
|--|--|--:|--:|
|5+8|100+108|10|5|
|5+8|101+107|45|45|
|6+7|101+107|5|5|
|6+7|102+106|45|55|
|6+7|103+105|109|144|
|6+7|104+104|45|45|

An ordinary column of a prism with $h$ holes has at most $16+h$ edges since a double use of a slot requires a hole. In the two five-dimensional chambers on its sides the [four-column bound](../../phase80/facet/README.md) is $D(z)=\min(32+4z,40+z-(z\bmod 2),48)\le36+2z$. Therefore each ordinary column is at least $u-72-2h$ when their sum is $u$. The excess over this lower bound is the sum of the two nonnegative affine deficits $36+2z-e$. We use cuts of excess at most two on each prism independently. The one quota pair requiring a different argument is discussed below.

The file split.py tests every aligned quota vector against the projection frequencies of the large-prism catalogue. When a compressed projection records the greatest connector count, all smaller connector counts consistent with size at least 130 are restored. For deficits 0 to 2 and $2\le z\le4$, the chamber catalogue in [phase85](../../phase85/q5/README.md) enumerates all slot multiplicities and admissible sheet colorings. For $z=1$ deficit at most two forces the four counts to be 9. For $z=5,6$ the only possible deficit is two and the full chamber size is respectively 55, 56. Use all marked columns of the [five-cube catalogue](../../phase63/nextfaces/high-five.json). All other hole counts have deficit at least three.

## Omission prices

Two fixed parallel graphs can have connectors only at an independent set of sites of their common graph. The omitted sites cover the common edges. In particular any matching charges at least its size in omissions. A maximum matching gives the exact price by König's theorem. The outer cut has only $128-85=43$ omissions. Across disjoint chambers add the minimum prices. Take their maximum across alternative cuts of the same prism. Projected connector bounds use the six-cube capacity and the maximum allowed by the 130, 131, 132 catalogues with the independent fallback for graphs of size at most 129. Common cuts also require at least 38 possible joins between the two near prisms. All canonicalizations in dual.py explicitly check the far word at each physical address.

The first stages use the tables in phase85/q5, phase87/q1 and phase88/q4, then recompute prices against actual far chambers. The gap-zero joint searches include the required connector count. Truncations of a price search retain a proved lower bound. Next exact.cpp tries every translation and every permutation realizing the aligned quotas from [130](../../phase73/atlas/), [131 and 132](../../phase64/census/). For a sorted quota vector it checks the number of distinct placements against the orbit mass times the multiplicity of its sorting permutations divided by 720. Two branches have a second complete catalogue, from [128 with 27 distinguished edges](../../phase83/loose/) and [129 with 26](../../phase74/near129/). The other 5+8 branch uses the complete low chamber pair and required join sites in strip.py.

For the other 6+7 cases the cheaper prism splits into two chambers. The omission bound is strengthened by requiring a sufficient independent connector set even when both outer matchings are tight. Sites exposed by a maximum matching are compulsory at equality since every allowed omission must hit a matched edge. Reversing an alternating even path from an exposed site permits exposing its endpoint. This gives the mandatory sites of all maximum independent sets. A fixed far link with both endpoints compulsory forbids the corresponding near link. If the target then fails, the two outer prices together must increase by at least one. Bound searches with too many comparisons or placements return the original lower bound. The second pass repeats this at all other eligible cuts.

## Joint test

The low prism is shared only across cases with identical aligned quotas and identical six words on its opposite prism. Every eligible high placement retains its own far partner and its own far links. Use a graph of compulsory low edges by discarding any unknown links. This can only weaken the restrictions. There are four sets of selected sites.

1. The 38 connectors between the near prisms.
2. The outer connectors at the low prism.
3. The outer connectors at the high prism, with 85 required across sets 2 and 3 together.
4. The connectors between the chambers of the low prism, with the exact column count required.

Each set is independent in a common graph. Each far link prohibits the triple consisting of the first three selections at that site. Each link in the high prism in the fourth direction prohibits selecting both corresponding sites from set 1 together with the site from set 4. The same rule uses set 2 for a link in the opposite low prism. At each node recompute maximum independent sizes on the sites still allowed. A compulsory site is used only when the corresponding demand requires equality. Branch over the possible omissions in an uncovered triple. In a three-set test drop the fourth constraint. The implementation is in column.inc. Its matching and mandatory-site routine agrees with an independent subset recurrence on all 1,048,576 pairs of three-cube graphs and allowed vertex subsets in control.py.

| Index | Scalar | Tight | Large catalogue | Repriced regular rows | High placements | Groups | Initial incomplete groups | Incomplete after retry |
|--|--:|--:|--:|--:|--:|--:|--:|--:|
|8|61,752|33,164|12,206|1,656|69,399|1,066|53|0|
|9|41,840|23,487|7,483|653|10,995|410|25|0|

The last five columns concern the regular 6+7 branches with first ordinary total 101, 102 or 104. The second-atlas zeros in the summaries denote branches for which this second catalogue was unused. All caps in a joint search mean unresolved. Every unresolved group is submitted again in full at higher limits. A zero is credited only when the group completed and had zero survivors.

## The exceptional row of index 8

Only row 59 has no cheap low cut. Its quotas are $(20,20,20,21,20,26)$ opposite $(21,21,21,21,23,25)$ on the near facet. On **each** of four low cuts of size 20 the two deficits sum to three. The residual ordinary sum 81 excludes a split with fewer than two holes on one side by $D$. Exactly one side therefore has deficit zero or one. Generate that entire side, called an anchor. Its quotas determine the companion quotas. The companion of deficit two uses the preceding tables. For deficit three a scalar upper bound suffices. We need no complete deficit-three graph catalogue.

Of 322 oriented cases 293 remain after these scalar tests, with 205 distinct far low graphs and 25,908 high placements. Take one anchor of each normal, with either choice of side. Intersections are four-cubes. Compare their 32 physical bits and also check every overlapping bit in the combined graph. The hash table compares full keys for equality. Never intersect candidates from two different far placements. Keep only choices consistent with all six original quotas. Four chosen anchors specify 172 of 192 edges. A direction with as many remaining slots as needed edges forces every such slot. Apply the three-set joint test to the resulting partial graph. A square already full or an insufficient capacity rejects every completion.

For the final cases split off the lowest-priced high placements, retaining exactly the nine triples in rare8.json for separate tests. Each combines a fixed near high prism with a fully fixed far facet. The missing site's coordinate order is preserved. A companion price against the chosen near high graph charges its omissions from the budget $64-38=26$, just as the companion price against the far low graph charges the outer budget.

After two or three anchors the vertices outside all their domains form a cube of dimension $n=4$ or 3. Its internal counts in all $n$ directions are determined by subtraction. **Every known edge at this step has both endpoints outside this smaller cube.** A matching in these known common edges can thus be added to a lower bound on the necessary cover inside the smaller cube. Let $s,t$ be the numbers of edges there in the sought prism and the fixed opposite prism. Any cover of size $r$ permits joining these graphs on its complement. Hence $s+t\le D(r)$ for dimension four, or $s+t\le\min(12+3r,16+r)$ for dimension three by the slot bound and the four-cube size ceiling 24. Each direction separately contributes a disjoint family of common edges of size at least the sum of its two counts minus $2^{n-1}$. Take the maximum of these bounds. The charge precedes the addition of any inferred boundary edges. Files core.inc and heavy.py implement this split. The latter also tests an augmented matching on the recorded edges at depth two.

The 205 groups reduced to 119, 21 and 8 in the successive passes. In the
third pass two unprocessed groups were carried forward together with the
six incompletely processed groups. After the split by price there were
nine exceptional high placements. All nine were rejected. The full
[last retry](rare-last4.json) for group 94 tested 2,327,765,171 overlaps
and reached 363,415,900 leaves. Of these, 5,814,136 reached the final
high comparison. Its 5,384,870 rectangle nodes yielded no survivor.
The retry took 207.366 CPU seconds. Earlier capped attempts at that
placement remain in the ledger.

## Replay

Run from this directory in the released project. The lightweight command checks arithmetic, attribution and completeness of the stored terminal groups. It does not re-enumerate physical placements.

~~~sh
python3 -B replay.py
python3 -B replay.py --list
python3 -B control.py
python3 -B replay.py --full 9
python3 -B replay.py --full 8
~~~

Full runs use Linux or WSL, Python 3.11 or later with NumPy, and g++ supporting C++20, AVX2 and BMI2. They recompile in temporary directories and compare deterministic fields. Catalogue completeness and prior exclusions are inherited. The 101 bank is regenerated and hash checked. Other catalogues are read from the preceding project stages. No SAT solver, GPU or network is needed. Individual measured CPU durations are in the receipts where available. They include compilation and are excluded from equality checks. Source and output counts can depend on compiler/library iteration details. Both matching costs and the final set of unresolved cases are integer results.

The CPU durations stored in the individual release receipts sum to
2,085.076 seconds for index 8 and 625.633 seconds for index 9.
The sums include retries. They omit unrecorded preparation, upstream
catalogue reconstruction, the local price and first scalar passes, and
exploratory runs. Every production stage ran individually. A local
lightweight replay of both final ledgers took 0.76 CPU seconds and 1.31
elapsed seconds, peaking at 92,836 KiB. The combined full wrapper was
assembled afterwards.
