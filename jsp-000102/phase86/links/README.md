# Joint q5 decisions by caching feasible adjacent placements

These are finite native searches. The inputs and reduction to four chambers, the omission budget of 43, the link quotas of 38 and 40, the capacity tables, and the domain of far labels are those in [phase 85](../../phase85/q5/README.md). The intersection construction is explained in [the pilot](../q5/README.md). The full decisions below read **all** surviving phase-85 arrays of their respective labels directly and do not depend on the interrupted pilot.

## Algorithm

For each class of far facets examined together, intersect the far edge sets in their original frames. Check that at each chamber the intersection coincides with that chamber of at least one member. For any array present in at least one label list, the minimum of **all** member prices in each chamber is thus a valid lower bound there. Our chamber bank stores the actual loss (32 minus the independence number of the common graph between the near placement and the intersected far chamber) and the sites compulsory in every maximum independent set. Every original solution survives when its far edges are deleted down to the common graph. A possible terminal of the relaxed problem would be checked against each eligible original marking, coherent on the entire facet.

For a fixed array, partition the chamber placements into contiguous runs of equal loss and enumerate all combinations of losses with sum at most 43. Choose the smallest available run adjacent to the prefix, starting anywhere. The adjacency condition controls order only. For each new link its required size is at least its axis quota minus the current upper bound for its opposite parallel link. When the four losses sum to 43, all four outer join sets must attain their local maxima. A link site between two compulsory outer sites is then forbidden if the common far link is present there. Otherwise we make no such exclusion.

In [visit.inc](visit.inc) two greedy matchings, one in each order, give quick upper bounds on independence after these bans. Each uses a distinct site from each shore for every matched pair. The exact bipartite matching oracle handles remaining cases. Cache the surviving entries of a run together with the matching upper bound. The key consists of the start of the run, the fixed neighbor, the mask of far link sites used for possible bans, and the required link size. Within an array, the frozen bank makes the start of a nonempty run determine its end. The results are independent of other placements. Check a second neighbor separately when present. Keep the minimum of the old and new upper bounds. The eight-set completion check handles all remaining square constraints. Exceeding the step limit anywhere gives an unknown.

## Optional cap for a chamber of gap two

[three.inc](three.inc) further reduces the bank for the later searches. The other three chambers have gap zero and form a path. Fix a placement of its center. For each neighbor, find the smallest possible outer loss allowing the connecting link its quota minus the initial capacity of the parallel link. The sum of those minima and the center loss bounds the loss on the three chambers from below. Subtract from 43 to bound the fourth loss from above.

If this last bound is attained, both minima must be attained and all outer sites are chosen at maximum capacity. On either link, if **every** placement at the minimum fails after the compulsory-site bans, decrease the fourth loss bound by one. Take the maximum over the center placements, stopping early once the center's cost and the two scalar lower bounds cannot improve it. If the path test reaches its 30,000-comparison cap, restore the original unrestricted price bound. Ignoring the other two links or any interaction between the two neighbor choices only enlarges the upper bound. Use this result separately for each array and take the maximum required cap for the bank shared with other arrays.

## Full decisions

| Far labels | Union of arrays | Native steps | Completed chamber tuples | CPU seconds including compilation | Maximum child RSS (KiB) |
|---|---:|---:|---:|---:|---:|
| 21,22,35,36 | 6,381 | 292,274,810 | 32,639 | 100.50 | 1,548,036 |
| 27,28,41,42 | 8,633 | 234,269,988 | 367,377 | 76.87 | 357,096 |
| 49,50,67,68 | 6,892 | 375,264,932 | 80,990 | 135.99 | 1,026,160 |
| 4,5,15,16 | 8,503 | 537,605,122 | 291,200 | 182.31 | 772,456 |

The first two searches did not use the optional path cap. In the last two searches the cap improved on 836 and 1,139 arrays respectively, ruling out 67 and 49 of those immediately. All final decisions in all four searches terminated with exclusion by the common graph. There was no coherent-marking retry and no limit exit in the final searches. These searches used the same matching and rectangle code as the pilot. The preliminary check of just the 278 open pilot rows cost 63.79 CPU seconds including three compilations.

The resulting upper cover has **29 ordinary sheet pairs, 57 far labels, 632,883 label–array pairs and 19,077 distinct ordered arrays**. The four phase-85 exclusions are also removed here. This excludes 114,781 more label–array pairs relative to the phase-85 cover. The full decisions took 495.68 CPU seconds in total including initial preparation and compilation for each component. This does not include the earlier pilots or optional checks.

## Commands

In this directory with Linux/WSL, Python 3.11+ and C++20, run

    python3 -B full.py
    python3 -B second.py
    python3 -B path.py 49
    python3 -B path.py 4
    python3 -B ledger86.py

The last command alone checks input hashes, complete coverage, step caps, status and source hashes against the sealed rows and prints the remaining cover. The four component commands also accept `--summary`. The C++ input combines the earlier phase-80 and phase-85 chamber and matching sources with [visit.inc](visit.inc). A source hash in each worker receipt covers this combined source before the C++ preprocessor reads its includes. The `full`, `second`, `p49-` and `p4-` receipts store all per-array decisions in the same row format as the pilot.

## Optional accelerated implementation

`python3 -B lazy.py 49 2` repeats a 275-array shard with quota-permutation tables, on-demand compulsory-site masks and an alternative exact computation of the banned-site capacity. In the last computation we isolate all banned vertices, calculate the independence number and subtract the number of newly isolated banned sites. Bank construction decreased from 26.52 to 18.80 CPU seconds.

`python3 -B cached.py 49 4` additionally reuses each unchanged matching in the rectangle recursion and calculates the number of available moves for all 32 sites in parallel. For each number of moves it keeps the bit set of eligible sites. Each new rectangle member updates these bit sets by partitioning the current sites according to whether that member can be banned. Descending update order preserves the old counts. The selected site is the first one at the smallest number of available moves. On this 321-array shard bank construction decreased from 17.59 to 12.81 seconds and search from 31.54 to 6.52 seconds. Both cross-checks compare all per-array counts, statuses and bank diagnostics with the original executions. Neither is needed for the exclusions.

`python3 -B links.py k` for k = 0, 1, 2 reruns the experimental 278-row subset. `python3 -B components.py` checks which components admit direct chamberwise prices, counting all candidate distributions of the residual matching budget prior to the placement tests. These counts alone do not establish any feasibility decision. The catalogue, previously known reductions, and the native correspondence and execution are external to Lean.
