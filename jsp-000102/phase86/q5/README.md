# Sharing four far-facet searches

The bounded sweep below reduces **24,005 class–array pairs to 1,112**, with the same 278 array IDs still open for each class. It does not exclude any of the four classes outright.

The present pilot covers exactly the first 32 sorted array IDs in the union of the surviving lists for far classes 21, 22, 35 and 36 of [phase 85](../../phase85/q5/README.md). IDs are zero-based. The near facet has directional counts (38,40,41,41,43,43,51), and the required outside join has size 85. The other 6,349 union IDs are outside the pilot.

## Why the shared search covers each of the four labels

Number a far edge by 64 times its axis plus the lower endpoint with the axial bit removed. In their stored orientations the four facets have a common subgraph with 299 edges. To obtain an original facet add one slot from each of {90,91} and {438,439}. The first choice affects only links. The second moves a heavy edge between chambers 2 and 3. The code intersects the actual 448-bit words and checks that in **each** chamber the resulting graph equals that of some original label. Consequently the minimum of the four phase-85 lower prices there is a lower bound on the omission count in that chamber of the intersection, for the given near quota. This step relies on equality in each chamber. Price minima for an arbitrary intersection could overestimate its cost.

Use the union of the four lists of available arrays. For each array retain the set of original labels at which it survived. The relaxed matching tests use the four common chambers and the common links. Deleting far edges leaves every valid placement of the near chambers and all eight join sets valid. All the near quota and link capacity tests are independent of the far label. The omission counts for the relaxed graph sum to at most 43, since 85 sites out of 128 must be joined. Thus enumerating all local costs above the conservative minima, subject to this total budget, covers any solution. A zero-slack forced site belongs to every maximum independent set of the corresponding relaxed intersection graph. The conditional bans from phase 85 for far labels 51, 52 and 70 are inactive.

At a surviving leaf we rerun the eight-set completion test with each eligible **whole** original facet, using that label in every chamber and link. The completions may be chosen afresh. This is an existential test over coherent labels. A step cap anywhere gives status 2 (unknown). Status 0 is exclusion, and status 1 would require follow-up reconstruction and independent validation of a graph.

## Prefix pilot

The four input list sizes are 6,336, 5,677, 6,317 and 5,675. Of their 6,381 distinct IDs, 5,630 are in all four lists. In the 32-ID sample there were 118 separate instances. Both approaches excluded every instance. The common graph already failed all 11 relaxed terminal tests, so the coherent-label retry path was unnecessary and untested here.

| Approach | Placement and completion steps | Chamber bank CPU seconds | Search CPU seconds |
|---|---:|---:|---:|
| Shared | 1,289,824 | 4.162 | 0.084 |
| Four separate searches | 2,977,666 | 15.712 | 0.196 |

The trials used 26.27 CPU seconds including compilation, 29.53 elapsed seconds and 342,640 KiB peak child RSS. Common search used 43.3% as many steps. Naively scaling its search time by 6,381/32 gives 16.75 CPU seconds **excluding** bank construction. This is only a reference rate. The deterministic prefix misses all seven IDs with slack 6, and increasing the bank capacity can change memory and setup costs substantially. No claim about completion of the whole component follows from the pilot.

## Bounded sweep

The sweep followed the pilot with three groups, in ascending order of the residual budget after the four conservative prices. All IDs in a group are sorted. Each search stops at two million steps. Encountering the attempt to take step 2,000,001 records an unknown. The external CPU limit stopped the last process. Only complete lines returned before that stop count as visited.

| Residual budget | IDs | Closed | Step limit | Unvisited |
|---|---:|---:|---:|---:|
| 0–1 | 4,014 | 4,010 | 4 | 0 |
| 2–3 | 2,084 | 1,935 | 149 | 0 |
| 4 or 6 | 283 | 158 | 60 | 65 |
| Total | 6,381 | 6,103 | 213 | 65 |

This consumed 187.70 CPU seconds including compilation and input preparation. The sum of the three worker wall times was 182.42 seconds, with peak child RSS 1,642,096 KiB. The recorded lines contain 974,131,749 step attempts and 11,905 calls to the relaxed terminal. No coherent-label retry was needed. Costs incurred in an interrupted line are excluded from those counts. The known upper cover for the whole q5 spectrum is now 724,771 class–array pairs across 19,150 different arrays in 73 classes. This total excludes 51, 52, 69 and 70 by the earlier results.

The open list in [summary.json](summary.json) gives the array ID, bit mask of eligible labels in order 21,22,35,36, and status 2 (step limit) or 3 (unvisited). Every mask is 15. One possible refinement is to compare a proposed relaxed cost vector with **all four** scalar prices of a single original label. Its actual cost must dominate both vectors componentwise. Taking the minimum sum of those componentwise maxima over the eligible labels improves none of the 12,705 trial cost vectors on the open list. Thus this scalar refinement alone cannot reduce the late workload. A possible follow-up is to build cached lists of compatible adjacent placements, especially before considering the most numerous gap-two chamber. This would target repeated pair comparisons directly.

## Reproduction

Run `python3 -B summary.py` for input, membership, resource-stop and ledger checks (about 1.35 CPU seconds). Run `python3 -B pass1.py` to repeat the bounded physical searches. Replay has a larger CPU allowance to make the result independent of hardware speed. It compares the recorded prefix of the third batch and leaves all extra lines outside the claimed coverage. Neither command changes recorded files by default.

From this directory run `python3 -B pilot.py` under Linux/WSL with g++ supporting C++20. It checks the deterministic fields of `pilot.json` and prints fresh timings. The rows are array ID, completed chamber tuples, coherent-label retries, steps and status. Key −1 denotes the intersection. The limit is 2,000,000 steps per array. The script composes its C++ source in memory and hashes that source. It reuses the upstream chamber generator, matching and completion routines for both runs. This comparison is therefore an algorithmic cross-check with shared code. It assumes the archived phase-84 far catalogue and phase-85 bounds and tables. To regenerate those tables see the upstream verification instructions.
