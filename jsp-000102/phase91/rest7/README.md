# Additional restored bases with near spectrum 7

Suppose a facet of a square-free profile-A graph on the eight-cube has ordered counts \((38,40,42,42,42,42,51)\). The opposite counts in this frame are \((47,45,43,43,43,43,37)\). Consider the 32 enumerated all-odd 303-edge bases that give possible opposites by deleting any two of their 39 selected distinguished edges. This calculation concerns additional bases after the [initial five](../base7/README.md) and [base 6](../retry7/README.md).

**Result.** The 26 remaining bases are excluded. Thus no distance-two opposite in this spectrum can have a 303-edge nearest odd labelling. Together the 32 base exclusions cover 23,712 distinct classes. After the distance-six result and this product family there are 39,112 possible opposites before the [additional transfer check](../base2/transfer.py). The original spectrum is still undecided.

All 465,196 remaining arrays were decided in 211 batches. The six earlier bases account for the other 81,479 arrays. One capped array was retried successfully. There are no pending rows. The [invocation log](invocations.json) transcribes the run totals from standard output, including 263.83 CPU seconds from 25 failed subprocesses. Ten invocations used 2,322.04 CPU seconds in total, including compilation, screening-table assembly, the failed attempts and all retries. Peak recorded worker RSS was 1,089,312 KiB. The last two invocations used the allocator setting `MALLOC_MMAP_THRESHOLD_=262144`. This setting is optional for replay.

## Method and scope

Use [restoration](../restore/README.md) to work at outer quota 83 for the larger far base. Indeed each of the two added edges could introduce only one full square across the cut. The unchanged near facet still obeys the profile-A restrictions, including the \(6+7\) distinguished-hole split across the cut with 38 edges. Therefore exclusion against quota 83 rules out every one of the 741 children of that base at quota 85. The proof does not need an unrestricted upper bound of 683. We use the scalar prices and tight-neighbor screens of the [32-base ledger](../base7/input.gz). The recorded base IDs refer to that order.

The [native worker](solve7.py) uses [the restored placement routine](../restore/try2.py) and the [cached pair minima](../base2/model.py) together with the [vector comparison](../base2/wide.py). The latter tests sixteen placements in parallel, finding two greedy matchings for each pair of graphs in their common-edge overlap. The size of either matching is a lower bound on required omissions. This test ignores site bans, which can only make it easier to fit the required joins. Placements that pass are compared by the ordinary pair routine. The scalar price cache fixes a midpoint placement, adjacent chamber and its quota, and the required link count. Incomplete computations are not cached as completed minima. During search the nonempty price ranges in sorted, immutable placement vectors are identified by their start addresses. Cache eviction leaves the search domain unchanged.

The five initial batch types are the maximum-deficit-one arrays and the four possible locations of the unique deficit-two chamber. Larger groups can be subdivided. A failed subprocess receives no credit, even for completed prefix rows. An array hitting the step cap remains open until it is decided in a successful retry. [summary.json](summary.json) lists the literal 448-bit base word and input-array coverage for every credited base, together with costs, batch hashes and any pending IDs. [report.json](report.json) lists precisely which additional bases have been excluded and hashes this phase's source dependencies. An untested or incompletely tested base contributes no exclusion.

## Reproduction

Use the earlier phases and the sibling directories `six7`, `six2`, `restore`, `base7` and `base2`. In particular `base2/model.py`, `base2/vector.inc` and `base2/wide.py` are required. From this directory run

    python3 -B status.py
    python3 -B solve7.py

These commands verify the archived counts, hashes, candidate generation and coverage. They trust the native execution records. To additionally regenerate all of the preliminary prices and screens and rerun the credited batches, run

    python3 -B ../base7/prices.py
    python3 -B solve7.py --full

The last command optionally accepts individual base IDs. Full replay needs GCC on Linux or WSL with AVX2 and BMI2. It inherits the extremal catalogues and phase-88 chamber routines. There is no new Lean verification of these native searches.

The optional control `python3 -B control.py` repeats base 15, array 2379. The initial 500-million-step run left this array pending. At the higher limit, both the vector worker and a worker with scalar pair comparisons excluded it in exactly 587,486,363 counted steps, including 258 completed tuples. The same input hash and decision row were verified. The scalar run took 16.38 CPU seconds with compilation. The [control](control.json) shares the chamber banks, path prices and search logic with the main worker. Its purpose is to check the acceleration on a demanding input.
