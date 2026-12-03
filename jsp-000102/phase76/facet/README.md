# Two saturated prism splits at 247 ordinary edges

Suppose a square-free eight-cube has directional counts 88 on $h$ and 85 on all seven other axes. Cut on a light axis $i$. In one facet let the count on $h$ be 51, the ordinary sum 247 and the minimum ordinary count 38, attained on $j$. **Neither side of the further cut on $j$ can have exactly four or five missing $h$-edges.** This native finite exclusion uses the complete 131/132 six-cube atlases, the six-cube upper bound 132 and the prism capacities from previous stages. It does not settle other splits, arbitrary profiles or the original 683 question.

## Coverage

There are 13 missing designated edges. Interchange sides on $j$ to put the smaller hole count first. The other five directions total 209. At splits 4+9 and 5+8 the two prism capacities sum to exactly 209, so both are attained. This forces 100+109 or 101+108 ordinary edges and 128+132 total edges. In the opposite $i$-facet the ordinary sum is 263 and the designated count is 37. Its two sheets normal to $h$ have 131 and 132 edges in either order.

The [previous workload census](../../phase75/near/README.md) can therefore be used as a complete domain for these two splits. In `pilot247.py` the 48 sorted ordinary quota patterns come from both opposite sheets, with all permutations and $85-q_j=47$. Subtracting all ordered upper-prism spectra from each sorted five-tuple before sorting the difference covers every permitted lower quota. The slot generator starts with one possible copy of each five-cube edge, two when an endpoint is a hole. A square whose four multiplicities sum above six must lose at least one unit. Branching by first loss and then distributing any remaining losses covers all words. On squares without an empty slot, both sheet labels must occur on the single slots. The coloring search imposes exactly these constraints. Emitting only prisms with no ordinary addition is safe by the attained capacities. The hole stabilizer and designated flip may normalize the lower prism because the upper prism is then placed using all six-axis permutations and translations, retaining every physical image with the prescribed designated count. This includes all roles of a repeated column count. The upper domain is the full 132 atlas. Neither pair count divides by lower stabilizers.

Across $j$ the selected joining sites form an independent set in the common graph of the two prisms. Thus a matching of size 27 rules out 38 joins. All remaining pairs have independence number 38 or 39. The earlier stream contains all maximum sets in the tight case but only placeholders in the slack case. We discard the join masks and reconstruct the common graph for each distinct consecutive pair. For independence number 38, every vertex exposed by a maximum matching belongs to every maximum independent set. Removing these vertices and their neighbors leaves the same maximum-set problem in the remainder. The inferred sites are checked against every tight mask in the stream.

For independence number 39, form disjoint alternating trees from the unmatched vertices. Each tree has a list of sites such that deleting **any one** of them leaves a perfect matching in that tree. The implementation checks these individual matchings and the perfect matching in the remainder. Put each entire list in one of two buckets. Missing a listed site in each bucket costs at least two units of independence, since they come from distinct trees. Thus every size-38 set contains an entire bucket. Both possibilities enter the search. This is the argument of `Buckets73.localBound` at threshold 38. The actual trees are checked in C++, outside Lean.

Within identical hole maps and quotas we may intersect ordinary edge sets. Translation, permutation of the five free axes, and designated flip are applied consistently. Each input is explicitly checked to contain an exported subset in its block. All subsequent tests use these subsets only to find edges certainly present. The nominal loss budget of 22 governs grouping, not rejection.

## Opposite sheets

Expand both complete atlases without a maximum-column filter. Check ordered bank populations independently by orbit volume. The two sheet spectra must add to $85-q$ componentwise. Both orders are included. In sheet $s$, a matching of size $a_s$ in the intersection of the exported ordinary subset with the far sheet forces at least $a_s$ missing $i$-joins. The budget is 43. A pair meeting it has at least one cost at most 21. First find all placements through 21, then all others up to 43 minus the least opposite cost. CUDA prunes only by explicit disjoint matching lower bounds, including length-three augmentations. The host computes exact matching costs for retained placements.

Let $E_s$ be the exposed sites of the chosen matching and $H$ the near designated sites. At most $43-a_0-a_1$ far designated edges may lie in $H\cap E_0\cap E_1$ because each requires a further omitted join. All 37 far designated sites must be independent in the common far graph. First test the whole graph, then bound the number outside this intersection by the size of its complement minus a matching size. Here the matching is taken in the subgraph on the complement. The sum of this bound and the remaining omission budget is always below 37 for cases passing the first tests.

| Smaller hole count | Placements | Tight pairs | Slack pairs | Partial boards | Grouped boards | Ordinary budget passes | Whole far graph passes | Final passes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 168,537,600 | 3,757 | 4,357 | 12,471 | 8,787 | 7,043,827 | 144,104 | 0 |
| 5 | 6,113,600,640 | 100,565 | 73,434 | 247,433 | 138,366 | 122,357,956 | 2,156,885 | 0 |

Later counts include repeated physical placements across different subset tests. None of these finite match computations is certified by Lean.

## Reproduction

In this directory use Linux/WSL, Python 3.11+, GCC with C++20 and BMI2, and CUDA. The quick check reads receipts only.

    python3 -B ledger.py

To rebuild the two earlier streams, generate the grouped boards, then rerun both sweeps, use the following commands. Separate directories are important because the older GPU build writes a restricted bank. This program always uses the complete replacement bank in the grouped-board directory.

    mkdir -p /tmp/c75 /tmp/f76 /tmp/g76
    python3 -B ../../phase75/near/pilot247.py /tmp/c75
    python3 -B ../../phase75/near/k45.py /tmp/c75
    python3 -B prepare.py /tmp/c75 /tmp/f76 22 1
    python3 -B ../../phase74/far/build.py /tmp/g76
    nvcc -std=c++17 --ptx /tmp/g76/filter.cu -o /tmp/g76/f.ptx
    g++ -std=c++20 -O3 -march=native -DGPU -I"$CUDA_INC" /tmp/g76/scan.cpp -L/usr/lib/wsl/lib -lcuda -o /tmp/g76/scan
    python3 -B run.py /tmp/f76 /tmp/g76 4 four
    python3 -B run.py /tmp/f76 /tmp/g76 5 others $(seq 0 17) 19
    python3 -B run.py /tmp/f76 /tmp/g76 5 heavy 18
    python3 -B cpu.py /tmp/f76 /tmp/g76

Set CUDA_INC to the toolkit include directory and use the native toolkit or a Windows developer prompt for PTX compilation. The largest sweep has a 225-second timeout, which may need increasing on slower machines. Scratch files live outside the source tree.

This run reused the two previous streams after checking their recorded hashes, and the existing phase-74 CUDA/host builds. The previous near generation took 45.89 CPU seconds. The new three sweeps totalled 268.10 CPU seconds and 272.64 elapsed seconds, peak host RSS 898,636 KiB. Two generations of grouped boards agreed byte for byte, the second with extra assertions (5.40 CPU seconds). The CPU-only control checked three entire grouped boards using simpler greedy filtering and the same host matcher (12.00 CPU seconds). It is a sample, with no claim of an independent full rerun. GPU memory and kernel time were not separately measured. The tested GPU host SHA-256 was `ac63ec95eb241d34eab7197b9fa3eb6d58f6be2a748cda9e872cd20a686d75a8`, PTX `f1cd71af850a06a1719f75dcc36befdd274f4adf926841d965370aaa40e250e7`. The JSON receipts for each sweep include deterministic SHA-256 hashes of the inputs and uncompressed output.
