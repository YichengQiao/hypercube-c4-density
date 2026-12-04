# A one-site transfer for two profile-A facet spectra

Assume a square-free graph with 683 edges and profile A. Use the
near-facet and opposite catalogue hypotheses of [phase 91](../../phase91/base2/README.md).
Opposite labels use the zero-based order of `transfer.rows(k)` before
removing the additional IDs in the preceding tally.
For the two spectra, the ordered near counts are respectively
(38,40,40,42,42,44,51) and (38,40,42,42,42,42,51).

| Near index | Prior labels | Grow to 302 | Distinct grown words | Newly excluded labels | Remaining at distances 0,2,4 |
|---|---:|---:|---:|---:|---|
| 2 | 56,105 | 3,760 | 103 | 369 | 48,426 / 3,512 / 3,798 |
| 7 | 38,966 | 3,612 | 104 | 371 | 32,523 / 2,978 / 3,094 |

The total remaining is 94,331. All 740 exclusions have distance
four. The catalogue and earlier exclusions are inherited. The
remaining labels have no decision from this pilot.

## Candidate tests and coverage

`grow.cpp` checks all 672 physical squares of each opposite and
marks every singleton missing edge on a square as forbidden. This
finds all single-edge extensions in all seven directions. There
are respectively 3,766 and 3,626 labelled incidences. Every added
edge uses axis 6. `grow*.gz` records each hexadecimal 302-edge
word together with [parent ID, distance, added bit] triples.

An actual near facet N and opposite F admit 85 crossing sites
independent in their common graph. Take any test word C whose
edges outside F are all incident to one site. Removing this site
leaves at least 84 independent sites in N intersect C. Thus every
matching of that graph has size at most 44. This one-site argument
also applies to any subgraph of a 302 parent of F and is independent
of the total size of C. We save work by intersecting nearby
parents. All resulting test words are square-free.

`clusters.py` proposes such intersections with at least 292
edges. A size and coverage ranking selects seven per spectrum
for screening. `covers92.py` searches over translations and
permutations preserving the original quotas. It independently
validates each reported witness by reconstructing the physical
word and the star at its covering site. The columns of each
`links*.gz` record are test ID, original opposite ID, permutation
index in lexicographic order, translation and site. The proof
requires only the recorded inclusions. Ranking and completeness
of this last search are unnecessary for the exclusions.

All seven tests for index 2 and tests 1,2,5 for index 7 were
decided. Test labels can overlap. The tally takes the union.
Every required array was excluded, with 32,890 and 35,730
completed placement decisions respectively. The other four
screened words receive no credit.

## Procedure and scope

`word92.py` uses the [phase-91 restoration worker](../../phase91/restore/README.md),
the [cached vector worker](../../phase91/base2/README.md) and
the 6+7 split of the 38-axis from [phase 83](../../phase83/loose/README.md).
It requires 84 outside joins and allows 44 omissions in both
screening and placement. The inner 38 and 40 quotas remain
unchanged. Chamber restrictions on N come from the original
graph. All outer matching prices are regenerated for C. This
is a native computation with inherited catalogue and matching
dependencies. There is no additional Lean verification.

Using the same prerequisites as phase 91, run from this directory

    python3 -B scan.py
    python3 -B covers92.py
    python3 -B summary.py

For price and placement recomputation run

    python3 -B summary.py --full

The fast ledger rebuilds the worker inputs from archived screens,
checks hashes, exact index sets and zero statuses, and verifies
the individual covering sites. The complete original workers ran
once. The two price screens took 40.65 CPU seconds, the ten
workers took 96.00 CPU seconds and the largest recorded child
peak was 1,399,740 KiB. The three invocations containing these
workers used 114.45 CPU seconds including compilation and setup.
The extension census, covering search and fast ledger took
respectively 1.42, 3.45 and 2.03 CPU seconds.
