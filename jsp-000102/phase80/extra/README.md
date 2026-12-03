# When a 297-edge facet has ordinary columns of sizes 38 and 39

Suppose a square-free graph in the eight-cube has profile $(88,85^7)$. Cut along an ordinary (85-edge) axis. Suppose one facet has 51 edges parallel to the 88-edge axis and 246 edges in the six other axes. If its ordinary counts include both 38 and 39, their sorted list must be
**(38,39,41,42,43,43)**. In this same order, the two six-cube sheets of the opposite facet must have counts **(22,23,23,22,21,21)** and **(25,23,21,21,21,21)**, up to interchange. This is a computer-assisted necessary condition. We leave existence for these counts open.

## Coverage

The [preceding facet argument](../../phase80/facet/README.md) leaves 13 multisets containing a 38, including three with a 39. We continue its unequal-quota enumeration at indices 3 and 5, using selector bits 8 and 32 respectively. The full domain in each case consists of all 8,594 deficient chamber representatives. The proof uses the earlier five- and six-cube extremal facts, the ordinary minimum, and the completeness of the marked chamber catalogues and of the [132-edge catalogue](../../phase64/census/atlas132.json.gz).

To see why this covers arbitrary near facets in these cases, split along the two small axes. The four chambers have 13 designated holes altogether. The capacities in the preceding argument sum to 170 while exactly 169 ordinary edges remain. One chamber is deficient by one. By reflecting the cut axes it can be placed first, and a common isometry can normalize that chamber. The other three are tested in relative placements with the requested column totals. On each of four links a matching in the common graph limits the number of joins. The corresponding forced sites and the prohibition of four joins at one address produce subsets of the possible near graphs, with at least one subset contained in each candidate. The earlier proof gives the branching rule. No oddness, periodicity or maximality is required.

For the opposite facet the 264 ordinary edges force two 132-edge sheets. Their counts add to 85 minus the near count on each ordinary axis. We check both orders. Two common matchings between corresponding sheets force omissions from the 128 possible outer joins, of which 85 are required. Let the matchings have sizes $m_0,m_1$. The remaining omission budget is $s=43-m_0-m_1$. It must be nonnegative. On the 64 sites of the opposite designated edges let $J$ be the intersection of the two opposite sheets. The 37 chosen sites must be independent in $J$. Let $W$ consist of sites of present near designated edges exposed by both matchings. Every chosen opposite designated site in $W$ forces an additional, distinct omission. Thus the required 37 cannot exceed $s+|W^c|-\nu(J[W^c])$, where $\nu$ denotes maximum matching size. These tests remain necessary when the near graph contains additional edges.

| Index | Six ordinary counts | Quadruples meeting link bounds | Exported subsets | Full quotas | Nonnegative budget | Opposite independent capacity at least 37 | Joint test passes |
|---|---|---:|---:|---:|---:|---:|---:|
| 3 | 38,39,41,42,42,44 | 190,015,200 | 1,249,408 | 218,461 | 538,311 | 63,530 | 0 |
| 5 | 38,39,42,42,42,43 | 185,883,939 | 2,385,976 | 328,348 | 259,102 | 63,591 | 0 |

Counts can include repeats. The last three columns count pairs of opposite sheets against the exported near subsets. Every export was checked in physical coordinates for all squares, hole counts and quota bounds. The full set of eleven pending multisets containing a 38 is in [ledger.json](ledger.json). Subtracting the unique pending 38/39 multiset from the six 85s and comparing ordered catalogue spectra gives the sheet counts stated above. Their labelled multiplicities are 2,048 and 6,144 respectively.

## Reproduction and trust

From this directory run

    python3 -B replay.py
    python3 -B replay.py --full

The first checks the recorded counts and independently sums the viable ordered spectra and placement masses. The second rebuilds temporary files and repeats all matching sweeps. Append `--case 3` or `--case 5` to `--full` to select a single sweep. Use Linux or WSL, Python 3.11+, and GCC C++20 on x86-64 with AVX2 and BMI2. Keep the earlier project sources in place. In particular the driver invokes [phase80/facet](../../phase80/facet/) with its existing dependencies, including the 132 catalogue, [the five-cube catalogue](../../phase63/nextfaces/high-five.json) and the host generators from phases 73, 74 and 78. No GPU or network is needed.

The calculations ran in parts. The two near and far sweeps took 521.60 summed CPU seconds and 521.38 summed wall seconds. The largest process in those sweeps used 155,260 KiB. Fresh setup took 17.69 CPU seconds with a 417,372 KiB peak. The full far sweep at index 3 was repeated on the fresh build in 51.76 CPU seconds and reproduced every output byte. After newline normalization the generated host and matching source were identical between builds. A scalar comparison at every 997th row agreed on all ten counters in 1,254 and 2,394 rows. This checks the vectorized prefilter, sharing the final matching code. Timings exclude exploratory trials. See [index 3](result.json), [index 5](result5.json) and [build and sample records](prep.json) for hashes and timings. These are native enumerations. The prior Lean theorems about chambers and physical matching implications do not certify these two sweeps or atlas coverage.

## Further computation

A periodic sample of every 137th deficient representative already gave 565,994 exported subsets for index 4. It gives no exclusion of that index. One way to reduce the cost is to precompute the possible far-sheet pairs from the unique ordered spectra, removing pairs with a common matching of size 28. The remaining pairs can be indexed by sheet. Near subsets can then be streamed and grouped by identical first sheets to reuse the first ordinary matching. Both orders are needed unless the near sheets are exchanged with the far sheets. No runtime or exclusion is claimed for this proposed computation.
