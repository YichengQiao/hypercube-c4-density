# At least three odd counts beyond a uniquely smallest column

Let $G$ be a square-free graph on the eight-cube with 88 edges along $h$ and 85 along each other axis. Fix one side of a cut along a light axis $i$. Suppose that side contains 51 edges along $h$, 247 across the six other directions, and 38 along one of those directions $j$. Then **at least three of the remaining five directions have odd counts on this side**. Of the [previous fourteen tuples](../../phase77/facet/README.md), nine remain unexcluded in [ledger.json](ledger.json). The result is computer-assisted and does not settle whether 683 edges are possible.

## Domain and search

The five counts sum to 209, so an odd number of them are odd. Previously they were proved to lie in $[40,45]$ with at most one above 43. The upper endpoint 45 also follows from the doubled-slot bounds $16+6$ and $16+7$ on opposite sides of $j$. To prove the statement it therefore suffices to test the five tuples with exactly one odd count. The ledger enumerates the tuples independently by combinations with repetition. The indices below are zero-based positions in the previous list.

| Index | Tuple | Near placements | Pairs with room for 38 joins | Grouped subsets | Final passes |
|---|---|---:|---:|---:|---:|
| 1 | 40,40,42,42,45 | 1,944,660,224 | 160 | 64 | 0 |
| 2 | 40,40,42,43,44 | 4,743,774,592 | 5,235 | 1,303 | 0 |
| 6 | 40,41,42,42,44 | 14,721,382,656 | 8,749 | 2,227 | 0 |
| 8 | 40,42,42,42,43 | 9,154,320,256 | 31,241 | 6,014 | 0 |
| 13 | 41,42,42,42,42 | 5,023,817,344 | 11,820 | 2,490 | 0 |
| Total | | 35,587,955,072 | 57,205 | 12,098 | 0 |

The [earlier reduction](../../phase77/facet/README.md) gives two prisms on cutting this side along $j$. They have 26 and 25 designated edges along $h$ and a combined total of 260 edges. Their sizes can be 128+132, 129+131 or 130+130. For the first case subtract each ordering of $(21,21,21,21,23)$ from the five counts. For each possible low spectrum generate **all** marked prisms including those with addable ordinary edges. The two other cases use the same complete atlases as before. For the double 130 we now retain any spectrum complementary in some order, without any 19-count requirement. For every case fix one prism only and enumerate all compatible positions of the other. The [ledger](ledger.py) checks all three resulting placement masses against separate spectrum calculations.

Every join set is independent in the common edge graph. Matchings of size 27 exclude 38 joins. The 57,205 pairs with room for 38 include 249 with room for 39. The [phase-76 matching proof](../../phase76/facet/README.md) recovers forced sites in tight pairs and uses two alternating-tree buckets in slack pairs. This time we concatenate the three streams before grouping. Every actual ordinary set contains a tested subset after the same isometry is applied to its holes and quota. Dropping ordinary edges only relaxes the intersection matchings.

The opposite side of $i$ requires two ordinary sheets of 131 and 132 edges with 37 designated joins. Both assignments of the sheet sizes are tested. There are only 43 missing joins across $i$. Each matching edge common to corresponding ordinary sheets requires a distinct omission. Let $B$ be the sites selected as near designated joins and exposed by both matchings. After charging the matchings, each opposite designated join in $B$ costs one more omission. All 37 opposite designated joins must form an independent set in the common opposite graph. The remaining omission budget plus the size of the complement of $B$, minus the matching number of the induced graph on that complement, must therefore reach 37. Of the repeated pair tests, 128,250,569 pass the ordinary budget and 14,634,776 pass the whole opposite graph test. **None** passes this last induced matching test.

## Replay and resources

Run `python3 -B ledger.py` for the inexpensive ledger and mass checks. It reads the recorded results. Full regeneration uses Python 3.11+, GCC C++20 on a BMI2 host, the CUDA toolkit and a local CUDA device. In Linux/WSL, set `CUDA_INC` to the directory containing cuda.h. If building PTX in Windows use the same nvcc arguments with Windows paths. Keep the host build and the replacement bank in different directories.

    mkdir -p /tmp/f78 /tmp/g78 /tmp/n78
    python3 -B ../../phase74/far/build.py /tmp/f78
    nvcc -std=c++17 --ptx /tmp/f78/filter.cu -o /tmp/f78/f.ptx
    python3 -B bounded.py /tmp/f78 /tmp/g78
    g++ -std=c++20 -O3 -march=native -DGPU -I"$CUDA_INC" /tmp/g78/scan.cpp -L/usr/lib/wsl/lib -lcuda -o /tmp/g78/scan
    for k in 1 2 6 8 13
    do
        python3 -B near.py /tmp/n78 "$k" || exit 1
        python3 -B far.py /tmp/n78 /tmp/g78 "$k" || exit 1
    done
    python3 -B cpu.py /tmp/n78 /tmp/g78
    python3 -B ledger.py

`bounded.py` changes how the ordered bank is held and uploaded. It allocates each spectrum exactly its orbit mass, checks the length again after insertion and copies to the GPU in 2-MiB blocks. It leaves the matcher and filter unchanged. The initial run used the phase-76 host for indices 1 and 2 and the bounded host for the larger banks. Rerunning index 1 under the bounded host reproduced the entire output hash. The bounded host SHA-256 was `02552583676db1744a5a9e67a2dfa8077f9fd821d69c70ca68d2d5f21ae75e12`. The PTX is unchanged from phase 76. All runs use the complete replacement bank.

The near, group and far receipts total **368.40 CPU seconds**. The largest reported process RSS was **1,229,532 KiB**. CUDA memory and device time were not separately measured. A host-only check with a different greedy prefilter scanned the full banks for one subset per tuple, choosing the subset with the most whole-graph passes. The five results agreed at the exact matching stages ([receipt](cpu.json), **21.52 CPU seconds** including compilation). This sample uses the same host matcher. Preparation, the extra index-1 scan and Lean compilation are separate from the core total. Public replay can reuse the group executable by adding `--reuse` to the second and later far commands.

## Lean scope

With the previous imports including `Facet77.olean` on `LEAN_PATH`, run `lean -j 1 Facet78.lean` under Lean 4.19.0. The file compiled with prebuilt imports in 3.07 seconds. `Facet78.sortedCover` checks the two lists for any sorted tuple satisfying the stated numerical bounds, with axioms propext and Quot.sound. `Facet78.odd` establishes the parity from actual directional counts, also using Classical.choice. `Facet78.threeOdd` applies the new explicitly named matching input `Facet78.checked` and the phase-77 hypotheses, additionally inheriting Lean.ofReduceBool. The physical atlas coverage and conversion of the native matching tests to this input remain outside Lean. There is no claim of an independently replayed full second sweep or a global UNSAT proof.
