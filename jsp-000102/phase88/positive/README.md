# Positive controls for indices 4 and 6

Both complementary pairs of facet quotas occur in actual square-free eight-cubes. The [explicit witnesses](witness.json) each have 674 edges and profile $(85,85,85,85,85,85,88,76)$. The last column is nine edges below the profile-A target. Both the 297-edge near facet and the 301-edge far facet have the required counts in one frame.

| Index | Near ordinary counts | Near graphs sampled | Far labels | Placement trials | Best joining column in this sample |
|---:|---|---:|---:|---:|---:|
|4|38,40,41,41,42,44|99|184|4,663,296|76|
|6|38,40,41,42,42,43|126|281|9,063,936|76|

The distinguished counts are 51 and 37. Each far ordinary count is 85 minus the corresponding near count. The common graph of each winning pair has 52 explicitly listed disjoint conflict edges and a compatible set of 76 sites. Thus 76 is optimal for that pair. The optimum with unrestricted near facets is unknown.

## Verify the graphs

Use Linux or WSL and Python 3.10+ without optimization.

    python3 -B build.py

This reads only witness.json and imports only the standard library. Bit $j$ of word $i$ denotes the edge whose lower endpoint is obtained by inserting a zero bit at position $i$ in $j$. Add 128 to both endpoints of far edges. The edges across the two facets are $x$ to $x+128$ for the listed sites $x$. The checker verifies all coordinates, the matching and every one of the 1,792 squares in each graph. The occupancy histograms in order 0 to 4 are $(1,294,67,1430,0)$ and $(2,310,32,1448,0)$.

## Reproduce discovery

    python3 -B build.py --search

This additionally requires GCC C++20 and the [phase-87 optimizer](../../phase87/positive/opt.cpp), its [coordinate helpers](../../phase87/other3/finish.cpp) and [the far census](../../phase84/spectrum/exact.json.gz). Each supplied sample has 64 near cores. For a nonempty set of required sites complete the axis-0 column to 38 in all ways compatible with those sites. The single index-6 core with no prescribed sites contributes just one matching-derived completion. Deduplicate the resulting words. Compare every near graph in this sample with every far label under all 128 translations and the two permutations of its equal column counts. Greedy and augmenting matchings reject positions that cannot improve the current best. A separate Python matching calculation supplies the winning sites and conflict edges.

Optional regeneration of the core samples uses the earlier [101bank](../../phase83/loose/101bank.json) and its source dependencies.

    python3 -B generate.py /path/to/101bank

Take the first 64 eligible records in the 5+8 hole generator at period one. Remove the addability and the cut-40 hole-balance tests because these controls need only square freeness and the displayed profiles. The checks of the explicit graphs do not depend on the coverage of this generator.

Generating both input samples took 3.96 CPU seconds, the search 3.55 and the witness check 0.004. Repeating the search with the saved inputs took 3.16 CPU seconds. These costs exclude construction of the earlier bank. All results here are native computational observations.
