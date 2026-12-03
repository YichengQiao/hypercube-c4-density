# Testing complete opposite facets with two small ordinary columns

Assume a square-free subgraph of the eight-cube with profile $(88,85^7)$. Let an ordinary cut have near counts $(38,40,41,41,43,43,51)$ in that order, with the last direction distinguished. Then **the opposite facet cannot be number 51, 52, 69 or 70** in the [77-class census](../../phase84/spectrum/REVERSE.md). Indices start at zero. Numbers 69 and 70 are the only two completions of the following ordinary sheets.
~~~
501742269 2076028123 3179178941 4141587326 4230903151 4251945937
3186981871 3887066745 2120865717 3185428907 2045175674 918378462
~~~
Their distinguished words are 17102867562262475934 and 17102867562265621662 respectively. Each row is a six-cube. The bit for an edge is its lower endpoint with the varying bit removed. Isometries act on both facets together. This is a native finite exclusion. The spectrum remains open.

## Chamber types and prices

Cut the near facet along directions 0 and 1, of sizes 38 and 40. Label its four five-cube chambers by the two fixed bits, bit 0 varying fastest. Opposite chambers are in the same frame. Write $h$ for the number of missing distinguished edges in an individual near chamber. By the [prior chamber theorem](../../phase82/forty/TIGHT.md), $2\le h\le4$. The four ordinary columns contribute at most $36+2h$. These four bounds sum to 170, and the actual sum is 168. Each chamber therefore has gap 0, 1 or 2. By the [prior split theorem](../../phase84/spectrum/README.md), each pair of chambers on one side of axis 0 contains at least five holes.

Generate all three chamber banks by the [slot enumeration](../../phase80/facet/single.cpp). For each hole mask, a horizontal slot incident to a hole holds up to two copies, the other slots up to one. Enumerate all ways to decrease those capacities to the exact target total, then assign each single copy to a sheet, forbidding a square on either sheet. Hole stabilizers and site isometries preserve the marked direction. The banks contain 155, 8,594 and 337,256 classes. When pairing chambers always allow all relative positions, including the swap of the two sheets.

For two placed chambers the joining sites form an independent set of their common edge graph. Each matched pair costs a different omitted site, so a matching of size $m$ bounds the number of joins by $32-m$. Bipartite matching gives the exact optimum. For two prescribed ordered chamber quota vectors, compute the maximum number of joins. For a given physical far chamber and prescribed near quota, compute the minimum number of omissions. All minima and maxima are separate until the physical tests below. The AVX2 version processes 16 distinct greedy matchings together, using the exact matcher whenever the incumbent could improve. The scalar and vectorized implementations agree on all used far prices at gaps zero and one.

Two independently known upper bounds allow early stopping. For any adjacent pair summing to $H$ holes, the sum of their ordinary totals and joins is at most the [six-cube capacity](../../phase69/quarter/README.md) at $H$. Also, if the full pair with joins has at least 130 edges, it occurs in the [130](../../phase73/atlas/) or [131/132](../../phase64/censuscheck/) atlas. Project every direction of every atlas representative onto the sorted pairs of directional counts on its two sides, permitting interchange of the sides. Use the maximum of the resulting connector bound and the bound from 129 edges for small graphs. The latter fallback is essential.

The four ordered local column vectors sum to $(41,41,43,43,51)$. Opposite link capacities must sum to at least 38 or 40 along the corresponding axis. Before the matching tests there are 29,872 ordered arrays per far facet. The prism bounds leave 24,972, the exact link bounds 20,100. Sum the four outer omission prices and require at most $128-85=43$.

## Shared placements

For each adjacent pair of gap-zero chambers, require the placements attaining the near link lower bound to meet the residual outer omission budget after the two other chamber minima. If the pair spends this budget exactly, in each common graph every site exposed by some maximum matching must be joined across the outer cut. A matching already accounts for every allowed omission. Alternating even paths from unmatched sites produce the exposable sites by reversing the path. Where both outer joins are compulsory and the far link exists, forbid the near link. The two-chamber computation in joint.cpp searches by increasing omission budget. If a budget search stops early, keep that budget as a lower bound. It never infers impossibility from a cap.

| Stage | Far class and quota array combinations |
|---|---:|
|Before prism and link bounds|2,300,144|
|After exact links|1,547,700|
|After independent outer prices|1,067,411|
|After shared tight placements|756,279|

The last line contains 19,159 distinct quota arrays. Every far class still has between 2,086 and 14,221 arrays, and all 16 hole orders. In [receipt.json](receipt.json) the row fields are far index, before shared test, after test at gap split 1+1 and 2+0 respectively, comparisons, price searches capped, banned-set tests, and distinct hole orders. [remaining.txt.gz](remaining.txt.gz) is the pre-terminal list of array indices for each far index. The zero-based indices refer to the first output of ledger.calc, with each entry giving the four quota vectors, hole counts, gaps and four capacities in link order 01,23,02,13. The checksum of this ordered index is in receipt.json.

## Complete physical test

Generate each required chamber with every one of its marked isometries, keeping exactly the ordered quota of the chamber. Retain all placements within the remaining omission budget. Enumerate the four actual matching costs by distributing a total excess up to 43 minus the sum of the four minima. A placement order chosen by domain size changes no feasibility conditions. Replace each known link capacity by the common-graph bound on the two placed graphs. Under a tight outer budget apply the forced-site exclusions. Under simultaneously tight near budgets reject a site compulsory in all four links.

For a fixed quadruple, the only unknowns are eight sets of 32 sites. Four outer sets together need 85 sites. The other four are the near links in two pairs, requiring 38 and 40 sites. Each set must be independent in its common graph. At a site with a far link, its two outer joins and the near link cannot all occur. Finally no site may occur in all four near links. These constraints cover every remaining type of square.

In seal.inc a node specifies banned sites. Recompute the eight matching bounds on the remaining sites. If a quota group is saturated, all exposable sites of every member are compulsory. Choose any outstanding forbidden triple or quadruple. At least one noncompulsory site in it must be banned. Branch on all such choices, rejecting a fully forced rectangle. Records with status 1 (survive) or 2 (budget exceeded) remain open until a later complete rejection.

The first sweep uses all four chambers at split 1+1. At split 2+0 it leaves the gap-two chamber free, charging only its unconditional minimum and link bounds. Neither split uses the final rectangle branching in this sweep. Later runs expand every chamber and enable the terminal. The counts at class 69 were:

| Stage | Input | Remaining | Limit per array | CPU seconds |
|---|---:|---:|---:|---:|
|First sweep|2,086|72 + 461|1,200,000|13.13|
|1+1|72|37|1,400,000|11.47|
|1+1|37|5|8,000,000|23.27|
|1+1|5|0|50,000,000|5.35|
|2+0|461|34|1,500,000|58.41|
|2+0|34|1|38,000,000|49.37|
|2+0|1|0|400,000,000|10.64|

Every input and row status, including all retries, is in [class69.json.gz](class69.json.gz). Last to close was index 16762 at 41,842,696 steps. The seven successful native runs total 171.64 CPU seconds excluding compilation, auxiliary tests and verification. The largest reported peak in the gap-two stages was 502,672 KiB.

## Exchanging a far edge

Take a supported facet and a forbidden facet whose only new edge is $uv$. Keep the near facet and the outer crossings fixed. If the new edge cannot be inserted upon replacing the entire far facet, the other three edges of its outer square must already be present. Hence the near copy and both outer joins at $u,v$ are compulsory. In fact the entire common graph must have matching number exactly 43. Otherwise it has an independent set of size at least 86 and one can choose 85 sites avoiding $u$.

Applied to number 70 with number 69 forbidden, the required edge is 20–84. In chamber 0 it is the distinguished edge 5–21. Reject any chamber missing that edge and ban all common neighbors of these two sites from its outer joins. Compute its matching price and saturated force set with these bans. The final test can ignore the bans, which merely enlarges that domain. [All 2,220 cases](class70.json.gz) close at a cap of 120 million steps per case. The actual maximum was 13,405,838 and the total was 610,111,071. This took 151.56 CPU seconds and 151.58 seconds elapsed with 1,077,588 KiB peak RSS.

Removing the two rows leaves 751,973 combinations in 75 classes. Checking all 512 quota-preserving motions, the only remaining one-for-one neighbors of these two facets are numbers 51 and 52. In either case the compulsory edge is 22–23 and the two outer joins are at 22 and 23.

This edge joins chambers 2 and 3 at site 5. Ban its common neighbors from that link, and the common neighbors of site 5 from the respective outer joins. This closes number 51. The difference from number 52 to 51 now also makes 20–84 compulsory, just as for 70. Number 52 uses a faster translation of adjacency matrices by simultaneous row and column flips. An odd translation exchanges the two parities, transposing the matrix. The code compares shifted matrices against the direct geometry throughout the gap-zero expansion.

| Class | Arrays | Total steps | Largest per array | CPU seconds | Peak RSS, KiB |
|---:|---:|---:|---:|---:|---:|
|[51](class51.json.gz)|2,093|489,715,233|33,961,709|131.27|523,904|
|[52](class52.json.gz)|2,216|447,393,565|11,224,006|105.77|893,916|

Both sweeps had a per-array cap of 100 million. Neither hit the cap. The remaining upper cover is **37 ordinary sheet pairs, 73 far facets, 747,664 combinations and 19,154 distinct ordered quota arrays**. Read remaining.txt.gz excluding 51, 52, 69 and 70. There are no further one-for-one neighbors of these four facets in this spectrum. The four excluded classes also reduce the upper cover of 1,021 far facets in the seven previously counted spectra to 1,017.

## Evidence and reproduction

Run in this directory on Linux or WSL, with Python 3.11+, GCC C++20 and AVX2. Use Python without optimization.

    python3 -B verify.py
    python3 -B finish.py --summary
    python3 -B other.py --summary
    python3 -B related.py 51 --summary
    python3 -B related.py 52 --summary
    python3 -B neighbors.py
    python3 -B control.py
    lean -j1 Rect85.lean

The first command rebuilds the joint worker and repeats all 77 shared tests using the supplied [scalar tables](tables.json.gz). It passed from an empty temporary directory in 15.54 CPU seconds and 18.69 seconds elapsed, peak 342,788 KiB. The summary commands check input regeneration and complete termination of every recorded case. To regenerate the scalar tables, then recompute every individual physical decision, use

    python3 -B verify.py --full
    python3 -B finish.py
    python3 -B other.py
    python3 -B related.py 51
    python3 -B related.py 52

The per-stage timings above are from the original individual runs. The two direct price sweeps took 79.48 CPU seconds. The 130+ projection, chamber census at gap two, near link tests and accelerated three-gap pricing together took approximately 47 CPU seconds before compilation overhead. The shared placements part took 7.24 CPU seconds with tools and inputs built. The native density bounds, earlier chamber restrictions, the two atlases, their correspondence to physical edges and the finite search remain external inputs to the formal work.

The control exhaustively compares the matching oracle and its compulsory sites with brute force over all 512 bipartite graphs on 3+3 vertices and all 64 sets of banned vertices. A second independent enumeration of all 16-bit assignments on 128 sampled two-site boards agrees with the rectangle brancher on 18,097 feasible and 10,703 infeasible quota queries. These are small-instance checks, not an independent repeat of the full search.

The three standalone Lean 4.19.0 lemmas Rect85.exposed, Rect85.saturated and Rect85.branch justify forced sites and the branching rule for given matching partitions and forbidden rectangles. They print propext and Quot.sound. Rect85.compulsory and Rect85.compulsoryJ prove the transfers for the actual 64-bit words given conflict on the forbidden marking and validity of the new one. They print only propext. None of these five results asserts an unconditional eight-cube exclusion.


The coordinator subsequently reran the complete four-class test in fresh temporary directories. See [cold-A](../cold-A.json) and [cold-related](../cold-related.json). The repeats use the same enumeration and compare the locks. They are separate from the independent small-instance controls.
