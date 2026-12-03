# A 102-edge horizontal pair of sheets with six missing marked sites

This computation excludes the **unaugmentable** lower prism in the following branch of the 683-edge problem. An axis of count 85 separates two facets. The near facet has 51 edges in the distinguished axis of count 88, and 246 edges in its other six axes. Its minimum ordinary count is 37. Cutting at such an axis $j$ gives two six-cubes with respectively 26 and 25 distinguished edges and 102 and 107 ordinary edges. Unaugmentable means no omitted ordinary edge can be added to the first six-cube while keeping it square-free. The [other computation](../lift128/) handles all augmentable first six-cubes. No individual hole mask or parity pattern is prescribed.

## Exhaustive lower list

In profile A the two far sheets have 264 ordinary edges in total and thus 132 each by the six-cube upper bound. Use all nine sorted quota vectors with minimum 37 from the prior [screen](../../phase73/near246/screen.json). The marked upper prism has 132 edges. Its four possible representatives have ordinary counts $(21,21,21,21,23)$, in some order. See the [direct marked census](../direct/README.md). Subtract every ordering of these five counts from the last five entries of each near quota vector. The sorted differences give all required lower profiles.

[The survey](survey.py) reconstructs the first prism from its six holes among 32 marked sites. Each ordinary five-cube slot has multiplicity 0, 1 or 2 in the two sheets. Only slots meeting a hole can have multiplicity 2. No projected square can carry more than six edges across the two sheets. The enumeration and exact coloring rule are the same as in the [direct marked census](../direct/README.md). Of 472 mask orbits, 90 contribute complete graphs with the required quotas. Sector 0, $(37,39,39,41,45,45)$, has no possible lower profile.

[The extraction](cores.py) minimizes the multiplicities under the hole stabilizer and the sheet choices under the remaining stabilizer, including marked-axis reversal. For each omitted ordinary edge it tests whether some square through that edge contains the other three. This distinguishes augmentable and unaugmentable graphs on the actual edge words.

| Lower prisms | Representatives | Labelled graphs at the fixed marked axis |
|---|---:|---:|
| Augmentable | 4,288,116 | 32,923,653,120 |
| Unaugmentable | 2,351,705 | 18,024,464,640 |

The [extracted masses](coresfull.json) agree by quota with the [direct counts](survey.json). A separate [orbit and deletion check](../lift128/mass.py) checks the full unaugmentable list and reconstructs the augmentable classes from the 129-edge parent list. The exploratory multiplicity-only grouping in [words.py](words.py) never determines which graphs are augmentable.

## Near placements

[The placement scan](pair.py) fixes each unaugmentable low prism and takes all 30,720 distinct labelled high prisms with the prescribed marked axis. Every simultaneous isometry used to put the low prism into the list leaves an allowed placement of the high prism. Low stabilizer duplicates are harmless. The count of distinct pair orbits divides each low prism's successful placement count by its stabilizer size, since every high stabilizer is trivial.

Before matching, [the projection](project.h) applies the inherited [small cube capacities](../../phase63/transfer/caps.txt), [five-axis capacities](../../phase69/quarter/) and [integer quota splits](../../phase71/column/quota.cpp). For each cut, sum capacities on the parallel subcubes belonging to any proper subset of the five residual axes. For all five, sum the five four-axis bounds and divide by four, or take the five-axis bound if smaller. Test whether each of the five alternative cuts admits two integral directional vectors adding to the required vector. When a proposed half has at least 131 edges and at most nine holes, require its exact hole set and directional counts to occur together up to isometry in the [131 and 132 census](../../phase64/census/). Six or fewer holes are impossible there. These are necessary tests on each cut separately.

The [intersection matching](../direct/all.cpp) rejects a placement if its common graph has a matching of size 28. A join set of size 37 would have to avoid both endpoints being selected on every edge of that matching, leaving at most 36 sites. The reverse enumeration retains 31,223,179 placements, or 31,091,618 distinct pair orbits.

## Coverage of join sets and far sheets

Use the [alternating forest proof](../../phase73/odd58/README.md) for the 64-site intersection graph. At independence number 37 the unmatched sites of any maximum matching are compulsory. At 38 or 39 the computation groups the alternating trees and permits respectively one or two deficient groups. Each admissible join set contains at least one of the resulting partial join sets. There were 223,433 placements at 38, 118,005 at 39 and none above 39. The implementation has a safe fallback of an empty join core above 39.

[Compression](compress.py) maps quotas and marked holes to common coordinates. It intersects edge sets within groups, including on the cut of size 37, keeping the exact hole mask and the original quotas. The loss parameter 13 controls when to merge groups. Single records with larger loss are allowed. The 32,732,090 partial join records give 8,511,031 boards. Each true near graph contains a board in its coordinate system.

For each board try both far ordinary sheets in every placement with the complementary directional counts. The [packing argument](../../phase73/odd58/README.md) applies with 85 original joins and 37 far marked edges. A conflict packing persists when more near edges are selected. Out of 473,113,284 far pairs passing the combined ordinary cost bound of 43, 3,869,652 also pass the far cost bound of 27. All violate the combined budget of 70 under the packing test. [The independent far implementation](../low/) agrees on all three totals in each of the eight sectors with the same board stream.

## Replay and scope

Linux or WSL, Python 3.11+, G++ with C++20 and BMI2 are required. Use a fresh temporary work directory. For GPU acceleration compile the inherited CUDA filter with its default stride. Adjust architecture and include path as needed.

~~~sh
python3 -B replay.py --ledger
python3 -B replay.py
python3 -B replay.py --geometry --work /tmp/near128-rebuilt
nvcc -std=c++17 -ptx -arch=compute_86 ../../phase73/odd58/check.cu -o check.ptx
python3 -B replay.py --full --ptx "$PWD/check.ptx"
~~~

Ledger mode compares the two far receipts and all preceding counts. Default adds lower census and extraction. Geometry adds all near pair scans and compression. Full adds far scans. Without PTX the CPU-only engine may need a larger timeout. The stored comparison hashes for binary streams depend on the enumeration order and the little-endian representation. The work directory uses about 1.7 GiB if retained. The far scanner processes 75,000 lines per batch. The recorded run of sector 7 enabled saving intermediate batches in a new directory. Default full replay recomputes every batch.

The stages were run individually. Host CPU seconds were 44.05 for the survey, 5.50 for extraction, 296.38 for placements, 94.04 for compression and 1,056.31 for the GPU-assisted far computation. The far runs totalled 1,073.79 elapsed seconds. Highest recorded host RSS was 1,027,588 KiB. GPU memory and the aggregate runtime of the one-command full replay were not measured. These figures exclude pilots and the independent far and orbit checks.

The explicit census, transport and packing searches are native computations. The abstract [forest argument](../../phase73/Buckets73.lean) has a Lean proof under a matching hypothesis. This directory supplies no kernel-checked proof of the enumerations or all their matching witnesses. The conclusion is specific to the stated branch.
