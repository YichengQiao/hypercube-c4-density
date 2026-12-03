# Four tight chambers cannot coexist

In the setting of the [one-hole result](README.md), **the four hole counts, in sorted order, must be (2,3,4,4) or (3,3,3,4)**. In particular every count belongs to the interval from 2 to 4. This computer-assisted restriction requires the directional profile, the facet counts 51 and 246 and the two further column counts 38 and 40. The two remaining cases have total chamber shortfall two. Their feasibility is open here.

## Coverage

The one-hole result deals with (1,4,4,4). For each of the three other zero-shortfall families, place the chamber with the largest hole count at A using reflections in the 38 and 40 axes. Keep AB/CD in direction 38 and AC/BD in direction 40. Normalize A under the isometries preserving the distinguished axis. The tight five-hole chamber has 55 edges and the tight six-hole chamber 56. Trying every marked axis of the right count in the [high five-cube catalogue](../../phase63/nextfaces/high-five.json) gives 901 and 7 marked classes respectively. All three other chamber positions still have their full labelled domains from [phase80](../../phase80/facet/README.md).

A link can use at most 32 minus the maximum matching size in the common chamber graph. Indeed the joined sites must be independent. The [histograms](pairs.txt) list both hole counts, the number of normalized first chambers and the labelled pairing counts at capacities 16 through 25. Adding maxima on the two links of each direction gives the possible orders in the table below. The transformation normalizing one chamber is always applied to the whole frame.

For each A enumerate B and C whose links pass the corresponding bound using the best possible opposite links. For D iterate the smaller inverse list of positions reaching the required BD or CD bound, transport back into the same physical frame, and test the other link. CD requirements at most 16 are automatic. Impose the uncut four-column spectrum after sorting. The earlier rectangle propagation tries each attainable pair of quota splits, excludes forced crossing squares and exports mandatory subsets, allowing extra missing joins. Caching exposable sites of a maximum matching only saves repeated computations. A site exposed by some maximum matching must be used by every maximum independent set. When all four links are at capacity, a site forced in all four gives an immediate contradiction.

Both six-cube sheets of the opposite facet have exactly 132 edges. For each ordered choice of directional counts completing the six quotas to 85, admit every labelled member of the [132 catalogue](../../phase64/census/atlas132.json.gz). Both orders are included. Use the [matching tests](../../phase81/q4/README.md) with 43 omissions and 37 required opposite designated edges.

## Finishing the mandatory subsets

A surviving pair records two opposite sheets and a subset of the near edges. For each choice of the two near/far common-sheet matchings let their sizes be $a,b$. The 85 outer joins require $a+b\le43$. Write $W$ for the near designated sites exposed by both matchings. Each far designated join in $W$ requires an additional, distinct outer omission. On the complement $Z$ use the far sheets' common graph $J$. Thus
\[
37\le43-a-b+|Z|-\nu(J[Z]).
\]
Changing the vertex order can change the exposed sites. Apply this test using five deterministic orders.

For each partly specified direction, form its common graph using the mandatory near edges on either side. Remove the already used sites and their neighbors. If adding one site fails the preceding necessary test, remove it too. On the remaining sites the number of extra joins is at most their number minus any matching size. If this still permits both quotas, branch on a site whose parallel far edge is selected. Omitting it removes the site. Including it reduces its quota, excludes its neighbors, and adds its edge to the corresponding common-sheet graph. Retest the matching bounds. Cross-direction conflicts created later may be ignored, which only enlarges the search. If no branching choice remains while all tests pass the program reports pending. No such outcome occurred.

| ABCD | Exported subsets | Far pairs passing first sweep | After completion | Near CPU s | Far wall s |
|---|---:|---:|---:|---:|---:|
|6232|121,670|4|0|6.88|4.06|
|5224|1,435,428|13,610|0|57.35|145.06|
|5242|250,687|0|0|19.12|48.82|
|5422|219,707|4|0|21.84|14.68|
|5233|586,471|358|0|29.69|93.49|
|5323|2,520,360|142|0|70.32|240.96|
|5332|549,390|114|0|21.42|95.08|

Counts include repetitions. The seven values per row in [tight.json](tight.json) are quota-compatible chamber quadruples meeting the link bounds, quadruples exporting subsets, subsets, subsets already at quota, opposite pairs passing the ordinary matching budget, pairs also allowing 37 opposite joins, and pairs left for completion. Of the 14,232 pairs, 134 failed before testing extra sites, 12,560 failed the 38 quota, and 1,538 took at most 104 branch nodes each. Per-order compressed records include the physical pairs and decisions, the near and far stream checksums, and measured execution costs.

## Reproduction and limits

Run from this folder on Linux or WSL with Python 3.11+ and GCC C++20.

    python3 -B tight.py
    python3 -B tight.py --python
    python3 -B replay.py --full
    python3 -B tight.py --full --case 6232

The default checks the ledgers and recomputes all 14,232 decisions using C++, with an additional deterministic sample using the independent Python representation. This took 5.69 CPU seconds and 6.89 wall seconds, peak 271,640 KiB. The Python option checks every decision twice. The third command independently reruns the one-hole case. Omit the case option in the last command to regenerate the other seven orders, including the opposite pair sweeps, ticket coordinates and semantic checksums. This requires the inherited catalogue and phase80/extra build dependencies. CPU-only regeneration can take considerably longer than the original run. Add --gpu for CUDA on WSL with nvcc in PATH and CUDA_INC pointing to the toolkit headers. Add --slow to disable the forced-site cache. Both cache modes produced identical 6232 streams. The full commands are provided for regeneration. The recorded full sweeps ran in stages with prebuilt tools.

The seven successful near, far and completion stages consumed 877.11 CPU seconds, including host time during device use. The six GPU-assisted far sweeps took 638.09 wall seconds altogether, including validation and transfers. The largest recorded near/far host peak was 190,288 KiB. These totals exclude the preceding one-hole result, setup, compilation outside the timed stages, pilot runs, a 25-second unfinished Python ticket run and subsequent checks. No independent device-memory measurement was made.

With Q481 and its imports built under Lean 4.19.0, set LEAN_PATH to the module directory and run

    lean -j1 Forty82.lean

The physical theorem Forty82.range proves the interval statement from previous finite inputs, chamber price bounds and an explicit refutation premise for tight boards. Its proof partitions actual edges and holes and uses Joint73.physical. The catalogue completeness, search, and derivation of the refutation premise from the native matching tests remain external. The kernel does not import the receipts. Printed dependencies for range include propext, Classical.choice, Lean.ofReduceBool and Quot.sound.
