# Restored base 6 at index 7

**Result.** The [previous pilot](../base7/README.md) left base 6 open after hitting resource caps. Here every one of its 12,814 eligible quota arrays was excluded. This excludes all 741 children of this all-odd 303-edge base. Together with the five bases excluded in the previous pilot, this excludes 4,446 distance-two opposites. The number of index-7 classes left after these six bases and the distance-six exclusion is 58,378, before any other tests.

The near ordinary spectrum is \((38,40,42,42,42,42)\) and the distinguished count is 51. The restored far spectrum is \((47,45,43,43,43,43,39)\). For each of its children the last count is 37. A child with 85 crossing sites would give a restored extension with at least 83 crossing sites because each of the two restored edges could create only one new square across the cut. The proof, ordered choice of bases, preliminary screens and inherited \(6+7\) restriction are those of the preceding pilot.

The native solver is the same as before with a smaller pair-result cache. Eviction only discards cached values. The run groups the input rows first by the maximum chamber deficit and, when it is two, by the position of the unique deficit-two chamber. A failing allocation would halve the batch and retry. In this run the five initial batches sufficed. They contained 10,843, 507, 536, 543 and 385 arrays. There were no failures, caps or unresolved decisions. The 68.32 CPU seconds include setup and compilation. The highest measured subprocess RSS was 721,492 KiB, with a 1,480 MiB virtual memory limit. The [summary](summary.json) gives the exact 448-bit label and the five batch hashes. The two earlier unsuccessful attempts were left unchanged and receive no credit.

## Replay

Use the same Linux or WSL environment and inherited inputs as for index 7.

    python3 -B retry.py
    python3 -B retry.py --full

The default rebuilds the set of required arrays from the preceding input, verifies input/source hashes and checks full batch coverage against the summary. Full replay additionally reruns all five decisions. It reads the previous screening results. To regenerate those preliminary results first run `python3 -B ../base7/prices.py`. The exclusions are computational and have no additional Lean kernel proof.

## Optional packing test

Let \(X\) be the graph of common edges of the near facet and the restored opposite. For nonnegative integers \(k,j\), take a multiset of edges of \(X\) using each vertex at most \(k\) times and each distinguished edge at most \(j\) times. In the original 85-site crossing configuration, 43 vertices are omitted. These cover all the common edges except possibly the two restored distinguished edges. Thus the multiset contains at most \(43k+2j\) copies. This reasoning also works with the disjoint union of the four local overlap graphs, because the chambers partition the vertices. In particular every ordinary-only matching has size at most 43. For capacity two per vertex and one per distinguished edge the upper bound is 88.

Run `python3 -B pilot.py` for a controlled comparison on the ten arrays with the most completed four-chamber placements. The optional test in [pack.inc](pack.inc) computes ordinary-only matchings and constructs an integral packing by augmenting paths. It checks all returned multiplicities and both sides of every capacity restriction. The diagonal of the 16-by-16 bipartite adjacency matrix represents the distinguished edges. A feasible packing above 88 would suffice for rejection, irrespective of whether it is maximum.

Of 79,711 completed placements with at most one unit of outer slack, the ordinary-only bound rejected 38,077. The second bound supplied no extra rejections in this sample. Search took 4.27 CPU seconds without the two tests and 4.13 seconds with them. The second run reused the compiled chamber data, so differences in setup time do not measure the pruning benefit. This single sample supports no claim of material speedup. The complete exclusion above uses neither optional test. The [comparison receipt](pilot.json) records 27.51 CPU seconds including compilation.
