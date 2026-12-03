# The minimum-36 case on a thirteen-hole side

Suppose an eight-cube has direction counts (88,85,85,85,85,85,85,85) and is square-free. On one side of a cut along an 85-edge axis, suppose there are 51 selected edges of the 88-edge direction and 247 edges in the six remaining directions. Then each of these six directions has **at least 37 edges on that side**. This result uses earlier small-cube bounds and exhaustive native computations. No assumption of maximality of the 51-edge column is needed. Other minima are outside the exclusion.

## The two saturated six-cubes

Cut the side on another ordinary coordinate. In each six-cube let k count missing designated edges. For k from 0 to 13 the corresponding five-column capacities are

```
80 85 90 95 100 101 104 107 108 109 110 111 112 112
```

The hole counts sum to 13. The two capacities sum to at most 211, with equality only at 6+7. Thus every ordinary column is at least 247−211=36. At equality the ordinary totals are 104 and 107, so the six-cubes have 130 and 132 edges respectively. The same equality conclusion holds on a 248-edge ordinary side with a column of size 37.

The Lean module `Prism73.lean` imports `Light71`. Theorems `Prism73.upper211` and `Prism73.equality` prove the five-column upper bound and equality geometry directly for an arbitrary physical eight-cube given `Quarter69.UpperInputs`, square-freeness, three distinct axes and the 51-edge count. The printed axioms include `Lean.ofReduceBool` from upstream geometry. The remaining catalogue and matching argument for 247 lies outside this module.

## Necessary charts

The opposite ordinary total is 263. Its two layers must have sizes 132 and 131. Subtract all paired direction spectra from six copies of 85. A near column has at most 45 by slot counting, and the upper bound on any four columns is 170 by summing four prism bounds of 36 plus twice the local hole count. This leaves 99 sorted near spectra among 1,402 paired signatures.

Use the minimum axis as cutting coordinate. Put the smaller hole mask first and normalize it by signed permutation. Try all relative positions of the other mask and all distinct ordered assignments of the five residual quotas. Among tied minimum axes take one with smallest minority hole count. As in phase71/column, enforce the bounds on subsets of columns, and require a feasible integer split of the quotas on every cut. For a six-cube of size 131 or 132 with up to nine holes enforce its exact designated mask and five counts from the census. The census admits no designated column above 25. Larger hole counts are allowed to pass this particular test. The minority count must be at least four because for any split with minority at most three the five-column capacity is at most 205. Finally sort the quotas together with the mask and identify translations and equal-quota permutations.

At minimum 36 this gives 3,658 charts. Normalize the six-hole half again, moving the opposite mask and quotas by the same signed permutation. There are seven possible six-hole masks. The 132-edge seven-hole half has other spectrum (21,21,21,21,23). Subtract each admissible ordering from the five combined quotas to obtain requirements for the 104-edge ordinary part of the six-hole half. Collect these requirements by normalized mask.

For each of the seven masks, `six.py` uses two bits per ordinary slot. When the designated endpoints are both present it forbids taking both edges, and an empty slot forces a loss bit. Otherwise each missing copy is a loss. Selecting an allowed quota profile bounds losses on each axis by its capacity minus that quota, using a guarded sequential counter. Actual losses and exact prefix thresholds give a satisfying extension of any square-free graph meeting the quota. A clause blocks each recorded 104-edge ordinary set in turn. Since 104 is the upper bound, blocking its supersets loses no other solution. Seven DRATs for the final blocked formulas have been independently verified in C. All 3,680 recorded graphs and all 30,720 labelled choices for the 132-edge half with designated column 25 are checked for squares in `pair.cpp`.

## Joins and eight-cube extension

The 36 internal joins form an independent set in the intersection of the two six-cubes. Of 6,612,608 pairs with the specified masks and combined counts, 57,602 admit 36 joins. Only 231 charts survive. The other five column counts have the following possibilities.

| Spectrum | Charts |
|---|---:|
|41 41 42 42 45 | 2 |
|41 41 42 43 44 | 11 |
|41 41 43 43 43 | 211 |
|41 42 42 43 43 | 7 |

A maximal internal join set containing a 36-set has size 36 or 37 by the upper bound of 248 ordinary edges. Branch on including or excluding a site. An isolated available site is mandatory for maximality. A matching gives the bound on remaining capacity. When this bound is tight all unmatched sites must be selected. Verify maximality at each leaf. The result is 191,888 maximal 36-sets and 42,796 maximal 37-sets. `cover.py` enumerates **all 1,772,404 exact 36-sets** in a separate search without maximality pruning, and compares the full sets to the maximal 36-sets and single deletions from the 37-sets. It also reads every exported line backwards, recovering both actual layers and the internal joins.

For a maximal 37-set, restoring one internal edge costs at most one external join across the initial cut. In this case require 84 external joins, keeping far quotas computed for the original 36-set. Otherwise require 85. The far heavy count is 37. All eligible far placements are enumerated under both assignments of the two layers. At the minimum axis they sum to 49, so each has at least 24 by the column bound of 25 for a 131- or 132-edge graph.

Use the [three-matching bound](../../phase72/repeat/README.md) with demands d=84 or 85 and 37. The two ordinary matching sizes must sum to at most 128−d, and the far common matching must have size at most 27. With W the selected near heavy sites unmatched by either ordinary matching, the sum of the two matching sizes, |W| and the matching size on the far common graph outside W must be at most 192−d−37. The primary scan gives 25,835,224 preliminary pairs, 2,986,384 meeting the ordinary budget and 1,028 also passing the full far matching. Every last pair violates the joint bound. The alternate physical permutation and matching implementation independently matches the last two surviving counts on all 234,684 rows, again with zero exceptions. Both scans share the catalogues, exported stream and GPU scheduler.

## Reproduction

Use Linux or WSL, Python 3.11+, python-sat 1.9.dev25, GCC and g++ supporting C++20/BMI2. The primary source inputs are phase63/transfer, phase64/census, phase71/column and phase71/five, phase72/repeat and phase72/bulk, and the project copy of proof/q6_recheck/drat-trim.c.

```sh
python3 -B replay.py
```

This command rebuilds the charts and layers, verifies seven DRATs, regenerates and checks the internal join stream, and checks its digest against the two final ledgers. To rerun the external joins as well, compile the two original phase72/bulk kernels and supply their paths. Adjust the architecture and include directory for the local GPU.

```sh
tmp=$(mktemp -d)
for k in filter lower; do
  nvcc -ptx -arch=compute_86 -std=c++17 "../../phase72/bulk/$k.cu" -o "$tmp/$k.ptx"
done
python3 -B replay.py --full --ptx "$tmp/filter.ptx" --other "$tmp/lower.ptx" --include /usr/local/cuda/include
```

The measured full cold run in WSL with CUDA 12.4 used 60.549 host CPU seconds. The two original scans used 14.124 and 11.445 CPU seconds in their scoring loops, with peak child RSS 332,544 and 329,320 KiB respectively. Omitting the PTX options selects CPU-only matching. Increase `--time` for this much slower alternative, which was not measured in full.

## Planning data

`python3 -B replay.py --estimate` also repeats the complete projected minimum-37 count of 16,930 and the random placement sample for larger minima. Under uniform sampling, a placement containing a quota chart has weight equal to the stabilizer order of the entire marked chart divided by the number of eligible minimizing axes times the stabilizer order of the normalized smaller half. Summed over its rooted versions a chart has weight one, by orbit-stabilizer. The exact results at 36 and 37 verify this identity numerically. At 38, 39, 40 and 41 the estimates are about 618,000, 1,855,000, 3,344,000 and 101,000 projected charts. The sample standard errors in `estimate.json` use independent Bernoulli draws as a model. These estimates give no bound on actual feasibility. The fixed-stride sample in `joins.json` is superseded by `cover.json`. The auxiliary `far.py` tests the far intersection in isolation, stopping at a positive placement for each signature when one exists.

