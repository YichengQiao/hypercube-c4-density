# A 298-edge facet with 51 designated edges has no ordinary column of size 38

Suppose a square-free graph in the eight-cube has counts $(88,85,85,85,85,85,85,85)$. Write $h$ for the designated direction of size 88. On either side of a cut along an ordinary direction $i$, suppose there are 51 designated edges and 247 ordinary edges. **All six ordinary counts on this facet are at least 39.** This computer-assisted result completes the nine outstanding cases from [phase 78](../../phase78/facet/README.md). It allows arbitrary graphs outside and inside the facet.

At 248 the same bound was known. At 246, if some column $j$ has size 38, **every missing facet edge in any of the five other ordinary columns already completes a square in that facet**. Otherwise insert it and delete a far edge in the same column. Delete its parallel opposite when present, to break the only possible new square across $i$. This preserves the whole profile and gives the excluded 247-edge situation. If two columns have size 38, this reasoning applies to every ordinary column. A [separate proof](TRIPLE.md) excludes three such columns at 246. The case of one or two remains open here. These are local requirements on a hypothetical graph. Neither general nonexistence nor profile-A nonexistence follows.

## What the native search checks

Assume an ordinary column $j$ has size 38. Previously, smaller counts were excluded. [Phases 76](../../phase76/facet/README.md), [77](../../phase77/facet/README.md) and [78](../../phase78/facet/README.md) leave just nine multisets of counts on the five other directions. The full receipts use zero-based indices in the original list of fourteen. All frequencies below include repetitions.

| Index | Other columns | Near pairs with room for 38 joins | Tested groups | Passes |
|---|---|---:|---:|---:|
|0|40,40,41,43,45|3,170|692|0|
|3|40,40,43,43,43|14,209|1,578|0|
|4|40,41,41,42,45|6,706|936|0|
|5|40,41,41,43,44|29,586|4,218|0|
|7|40,41,42,43,43|157,339|20,600|0|
|9|41,41,41,41,45|41,117|44,606|0|
|10|41,41,41,42,44|18,971|2,252|0|
|11|41,41,41,43,43|754,783|802,123|0|
|12|41,41,42,42,43|158,198|20,204|0|

On cutting the near facet along $j$, the two six-cube prisms contain 26 and 25 designated edges, respectively. The allowed total sizes are $(128,132),(129,131),(130,130)$. We retain every eligible marked class, including augmentable graphs. The first sector generates all needed low spectra by subtracting every ordering of the other prism's spectrum $(21,21,21,21,23)$. The exact domains, catalogue provenance and per-column range argument are in phase 77. [The ledger](ledger.py) compares all placement counts with independent spectrum masses.

Fix one prism only. Iterate every compatible isometric placement of the other with its designated coordinate in the correct position. The new [near filter](near.cpp) implements this enumeration in batches using the earlier CUDA matching tests. It indexes one bipartite shore by the five low bits, appending their parity as bit 5. Taking an edge in direction $d<5$ flips bit $d$ on the other shore, and direction 5 leaves the index unchanged. Hence the bit-parallel tests act on the actual common graph. A matching of size 27 rules out 38 joins. The host recomputes exact matchings on the remaining pairs. Of **486,935,919,232** relative placements, **1,184,079** near pairs remain. Their independence numbers are 38 or 39, with **427,935** of the latter. The tight-site and two-bucket reductions from phase 76 give **897,209** groups. Each actual near graph contains at least one tested subset of ordinary edges after simultaneous relabeling of its holes and counts.

The far facet must have 37 designated joins and 263 ordinary edges, hence two sheets of sizes 131 and 132. We test both assignments and all ordered spectra adding to the six complementary counts. Let $m_0,m_1$ be matching sizes in the two intersections of corresponding near and far ordinary sheets. Joining the facets by 85 edges leaves just 43 omissions, so $s=43-m_0-m_1$ must be nonnegative. Thus at least one size is at most 21. The scanner first searches both banks up to 21, then revisits each side up to 43 minus the smallest size found on the other. The surviving matching pairs are tested individually.

Let $J$ be the far sheets' common graph and $B$ the near designated sites left unmatched by both ordinary matchings. Far designated sites are independent in $J$. Each one in $B$ requires a new omitted edge across $i$, disjoint from all omissions already charged. On the remaining sites, an induced matching gives the bound
\[
  37\le s+|B^c|-\nu(J[B^c]).
\]
Of the pairs tested, **656,325,835** have $s\ge0$, **15,290,074** also allow 37 sites in $J$, and **none** satisfies the displayed inequality. For the Lean leaf corresponding to this last test, use the two ordinary matchings and the induced matching in $B^c$. Every marked site in $B$ is left free in all three.

## The largest case

Index 11 requires ordered totals $(44,44,44,42,42,47)$ on the far sheets. [opposite.cpp](opposite.cpp) first removes any 131 placement for which **every** 132 placement of complementary spectrum gives a common matching larger than 27. If two coordinate permutations of the same 131 representative pull back the required totals to the same vector, their composition with one inverse preserves those totals. It carries every eligible mate to a mate of the second placement. Translations do likewise. Thus we need only test one placement per distinct pullback per representative. All placements in the passing classes are then restored, with duplicate removal and orbit-size checks. Among **17,689** tests, **10,952** succeed. Including all 132 placements, **8,736,960** of **13,769,280** entries remain. Another 12,288 have empty complementary banks and need no tests.

[fast.py](fast.py) reorders GPU blocks by bank interval to reuse memory. It preserves the 2048-entry blocks, checking the total number emitted. [sweep.py](sweep.py) processes contiguous intervals of 40,107 rows, except the last 40,090. Each shard records a digest of all its per-row statistics. The ledger checks adjacency, coverage, both orders and zero failures. The other eight cases use the unmodified phase-78 far matcher.

## Verification and cost

Run `python3 -B ledger.py` for receipt consistency and `python3 -B triple.py` for the separate physical 35-chart test. The first command does not regenerate the large sweep.

Full replay needs Python 3.11+, GCC with C++20 and BMI2, CUDA headers and driver, a local NVIDIA GPU, and the earlier inputs. Use fresh scratch directories, as the low-spectrum generator caches its output. Run these commands in this directory with `CUDA_INC` set to the directory containing `cuda.h`. Windows nvcc can create the same PTX using Windows paths.

    set -e
    mkdir -p /tmp/f79 /tmp/g79 /tmp/n79
    python3 -B ../../phase74/far/build.py /tmp/f79
    nvcc -std=c++17 --ptx /tmp/f79/filter.cu -o /tmp/f79/f.ptx
    python3 -B ../../phase78/facet/bounded.py /tmp/f79 /tmp/g79
    g++ -std=c++20 -O3 -march=native -DGPU -I"$CUDA_INC" /tmp/g79/scan.cpp -L/usr/lib/wsl/lib -lcuda -o /tmp/g79/scan
    python3 -B run.py /tmp/n79 /tmp/g79 prep
    python3 -B run.py /tmp/n79 /tmp/g79 9 --pilot
    python3 -B run.py /tmp/n79 /tmp/g79 1 --near
    python3 -B control.py /tmp/n79
    for k in 0 3 4 5 7 9 10 11 12
    do
        python3 -B run.py /tmp/n79 /tmp/g79 "$k"
    done
    python3 -B sweep.py /tmp/n79 /tmp/g79 --bank
    python3 -B sweep.py /tmp/n79 /tmp/g79
    python3 -B cpu.py /tmp/n79 /tmp/g79
    python3 -B ledger.py
    python3 -B triple.py

The scripts compare regenerated results to receipts unless `--record` is passed. The scratch files occupy about 1.3 GiB. Index 11 uses the special sweep after grouping. A completed shard can be skipped on restart via `SHARD_START`. Check that all 20 were actually run if requesting full regeneration.

The nine near/group/far runs took **754.67 CPU seconds** and **764.66 summed wall seconds**. Adding the recorded preparation, controls, opposite-bank construction and triple checks gives **794.97 CPU seconds** and peak individual process RSS **606,192 KiB**. Preliminary tuning, some extra compilations and Lean runs are outside these sums. The local RTX 4090 Laptop GPU was available for at most 15 minutes of device execution. The full main wall sum above already includes host work during its GPU runs. Final-shard software timing was added starting with shard 5, measuring launches and synchronization without altering matching or output. No full device-only time was measured. No cloud service was used.

The pilot compared both near routes on 3,072,000 placements. As a positive control, index 1 reproduces three old streams, including 192 actual join-set rows. [control.py](control.py) checks the original SHA-256 after reordering those rows. For each of the nine indices, [cpu.py](cpu.py) reran the row with the most whole-graph passes (within the first shard for index 11), using the original full far bank on CPU. This includes a test without the new preprocessing. All exact final counts agreed on these samples. The control reuses the exact host matcher. There was no second full independent run.

## Formal scope

With `Facet78.olean` and earlier dependencies on `LEAN_PATH`, run `lean -j 1 Facet79.lean` in Lean 4.19.0. Compilation with prebuilt imports took 1.84 wall seconds. `Facet79.middle39` and `Facet79.saturated` are physical implications from previously named finite inputs and the new external matching proposition `Facet79.checked`. They inherit propext, Classical.choice, Lean.ofReduceBool and Quot.sound. The atlas coverage and realization of the matching proposition by the C++/CUDA/Python sweep are outside Lean. [Triple79.lean](Triple79.lean) separately checks the projected chart obstruction and integer arithmetic. No complete SAT unsatisfiability certificate for the original problem is claimed.
