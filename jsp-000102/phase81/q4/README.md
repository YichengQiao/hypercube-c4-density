# A 38-edge column forces five columns of at least 40 edges

Consider an eight-cube graph free of full squares with directional profile $(88,85^7)$. Cut along any ordinary direction with 85 edges. Suppose one facet has 51 edges parallel to the distinguished axis and 246 edges along its six ordinary axes. If an ordinary count on this facet is 38, **each other ordinary count is at least 40**. The ten remaining spectra containing 38 are listed in [ledger.json](ledger.json). We do not assert that they are realizable. This is a computer-assisted result about a particular facet size and profile.

## What the sweep checks

The [first chamber argument](../../phase80/facet/README.md) excludes two counts of 38 and three spectra containing 38 and 39. [Two more exclusions](../../phase80/extra/README.md) left only (38,39,41,42,43,43) among the spectra containing both counts. Its index is 4 in the list of unequal quotas. The variable name q4 here refers to this index.

The four chambers cut out by the 38 and 39 axes contain 13 designated holes and 169 ordinary edges in total. By the preceding capacity argument exactly one chamber is one short of capacity. The 8,594 marked representatives of this deficient chamber are sufficient when the other three tight chambers range over all relative placements. Reflections put the deficient corner first. A *single common* change of coordinates normalizes that chamber. The sets of edges joining neighboring chambers are independent sets in their respective common graphs. Where a link needs to reach its matching bound, every site that any maximum matching leaves exposed is forced. Four joins at one site are forbidden. The previous algorithm branches on possible omissions and keeps mandatory subsets. Each true near facet must contain at least one export.

The revised implementation in [build.py](build.py) stages the preceding source. Initially it uses the four matching bounds and forced sets already computed for that quadruple. In link order AB, CD, AC, BD these are the two first-corner calculations and the two regular-link cache entries transported by a common isometry. Restricted matchings following site prohibitions are recomputed as before. The four adjacency arrays are initialized on demand. The deficient root in zero-based position $t$ is processed in shard $t\bmod16$. All 16 shards are required.

On the far side both ordinary six-cube sheets must have 132 edges. In sorted near-axis order their spectra must be (22,23,23,22,21,21) and (25,23,21,21,21,21). The two labelled banks have 2,048 and 6,144 members, and both orders are checked. The common ordinary matching sizes $m_0,m_1$ cost at least their sum out of 43 available omissions. Hence at least one is at most 21. This justifies the two-pass scan, first at 21 and then at 43 minus the best complementary first-pass size. Every prefilter rejection is by a matching, using greedy choices and, on the GPU, disjoint augmenting paths.

Let $J$ be the common graph of the far sheets. Its 37 designated joins must be independent. Among the 64 sites let $W$ be those with a designated near edge exposed on both corresponding sheets by the two ordinary matchings. Each far join in $W$ costs an additional distinct outer omission. The last necessary test is therefore
\[
  37\le 43-m_0-m_1 + |W^c|-\nu(J[W^c]).
\]
These obstructions hold even if the near facet has more ordinary edges than the exported subset.

## Counts and resources

| Stage | Count |
|---|---:|
| Quadruples meeting the four matching bounds | 2,238,146,778 |
| Quadruples exporting at least one subset | 44,594,673 |
| Exported mandatory subsets | 68,767,301 |
| Subsets already meeting all six quotas | 6,056,483 |
| Far pairs passing the ordinary matching bound | 5,513,645 |
| Among those, pairs supporting 37 far joins | 359,454 |
| Pairs passing the joint test | **0** |

All counts can include repeats. Every subset passed the physical quota, hole and square checks. The ledger count vector begins with the number of roots and the first four table entries. It then gives first-pass mass and survivors, second-pass mass and survivors, pairs considered, and the last three table entries. Separate raw prefilter counters in each shard can differ between CPU and GPU. They are excluded from the semantic comparison.

The measured 16-shard sweep used 1,399.267 summed CPU seconds, with 1,398.769 summed wall seconds across stages running partly in parallel. The latter includes 133.275 seconds for calls to the GPU-assisted matcher including host work. We did not measure device-only time. Peak per-process RSS during the sweep was 129,380 KiB. Setup reproduced the inputs and staged sources in 29.37 CPU seconds with a 417,628 KiB peak. Timings exclude pilots and the following two repeat checks.

For shard 0 the original near program reached identical statistics and the identical binary stream of 4,791,521 subsets in 137.78 CPU seconds, compared with 78.10 seconds for the revised program. A CPU-only far rerun for that entire shard in 127.42 CPU seconds gave the same complete semantic output digest, including all per-subset exact matching counters. See [comparison.json](comparison.json) and [prep.json](prep.json). These comparisons share the geometry, atlas and final matching code. We did not repeat the other 15 full shards on CPU.

## Reproduction

Run from this directory.

    python3 -B replay.py
    python3 -B replay.py --full --index 0 --original
    python3 -B replay.py --full

The first command checks the small ledgers, including the preceding reductions. The others rebuild the programs in temporary directories and repeat the indicated sweeps. Individual shards can be repeated by index from 0 to 15. Full replay uses CPU by default. Add `--gpu` to use CUDA for the initial matching filter, with nvcc on the path, the CUDA driver library and a CUDA header directory specified by `CUDA_INC`. Each sweep compares the SHA-256 of the raw near stream and of every far row's seven variable exact counters, in order, packed as little-endian unsigned 32-bit integers. The first-pass mass is constant and checked separately. All three modes use the archived [phase80](../../phase80/extra/README.md) code and its dependencies. Full execution needs Linux or WSL, Python 3.11+, GCC C++20, x86-64 with AVX2 and BMI2, and GNU time with English output. The recorded sweeps and repeat checks ran in parts. The driver combines these operations and releases each shard's scratch storage before the next.

## Lean and the external inputs

With the earlier imports built in `LEAN_PATH`, run `lean -j 1 Q481.lean`. In Lean 4.19.0 the check took 1.77 wall seconds. `Q481.separate` derives the bound on a physical facet from `Profile74.Finite`, `Facet80.checked 38`, `Facet80.low39` and the new matching hypothesis `Q481.last39`. The latter covers all three remaining spectra, including the two in phase80/extra. The printed axioms are `propext`, `Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`. The chamber and far atlas coverage, native sweeps, and their translation into the quantified matching inputs remain outside this Lean theorem. No claim about the global 683-edge question follows from this facet restriction alone.
