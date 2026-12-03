# A facet with 51 designated edges, 248 ordinary edges and a column of 38

No square-free eight-cube of profile $(88,85^7)$ has this facet with minimum ordinary count 38. The facet normal $i$ is an ordinary axis and the designated axis $h$ has global count 88. This is a computational exclusion conditional on the inherited complete six-cube atlases and capacity theorem. It is the native input to [Facet75.top39](../Facet75.lean). The earlier minimum-37 exclusion and lower bound are separate inputs. There is no restriction on square parity or on the placement of the 85 edges along $i$.

## The finite near family

Put a minimum ordinary axis $j$ in position 5 and the designated axis in position 6 of the seven-cube. Cut along $j$. The halves have $k,13-k$ missing designated sites, where $k\le6$ by orientation. By the [prism capacity](../../phase69/quarter/README.md), the upper bounds on their combined five ordinary counts are respectively $192,197,201,205,209,209,211$ for $k=0,\ldots,6$. We need 210, so the only two possibilities have designated counts 26 and 25, and ordinary counts $(104,106)$ or $(103,107)$ respectively. In a six-cube two column counts sum to at most 48 by its 16 parallel squares, so the designated axis is unique.

Use the [74 marked census](../../phase74/direct/README.md), [129 census](../../phase74/near129/README.md), [130 census](../../phase73/atlas/) and [131 and 132 atlases](../../phase64/census/). The lists have 421 and 482 classes in the first case and 65,729 and 4 in the second. Fix one prism and exhaust all placements of the other by permuting the five ordinary axes and translating in six bits. The 38 joins along $j$ must form an independent set of the common-edge graph on 64 sites. Greedy disjoint edges and then augmenting paths reject matching sizes above 26. No size below 26 occurred. For size 26 all unmatched sites must be used and exactly one endpoint per matched edge must be used. The primary code branches with forced-neighbor propagation.

| Two ordinary totals | Placements | Admissible pairs | Exact 38-site choices |
|---|---:|---:|---:|
| 104+106 | 1,484,405,760 | 214 | 222 |
| 103+107 | 2,019,194,880 | 327 | 391 |

[The physical checker](inspect75.py) recovers actual edges, checks all 672 squares and searches for single-edge additions in all seven directions. All 613 choices are saturated, without applying any saturation hypothesis. Every minimum axis is unique and every graph has trivial stabilizer. Normalize the ordinary counts, translate so that the majority heavy-hole bit is zero in each of the five permutable axes, and try all remaining permutations and both designated orientations. Odd hole count gives an unambiguous majority. The minimum-axis orientation is fixed by the ordered hole counts. This leaves 613 different canonical words.

[An independent count](cross.cpp) starts from the same prisms, fixes the lower prism in both cases, changes the even-site representation, and counts all independent sets by branching on matched odd vertices. It includes all 7,680 motions of each upper representative, with repeats. Multiply each count by the two marked orbit volumes and divide by 7,680 to get the labelled mass for fixed $j,h$ and fixed low-hole orientation. This averaging applies regardless of stabilizers. The weighted counts agree with the distinct physical representatives in each split and spectrum. The total number of motion trials is 3,577,635,840.

The uncompressed SHA-256 of [near.txt.gz](near.txt.gz) is `fee970fcbe90ebbc1063d426b39f537b3d1fa54d1eec6fc39a900be523c37dad`. The first integer of a row is the 64-bit designated hole mask. The next twelve words are the six ordinary columns at $h=0$, then at $h=1$. Delete the varying coordinate from the six-bit address to obtain the corresponding bit of the 32-bit column word. The final six integers are the ordinary counts in this coordinate frame.

## Opposite sheets

Cut the opposite facet along $h$. Its ordinary sheets have $510-248=262$ edges in total and hence have sizes $(132,130)$ or $(131,131)$. The opposite designated count is 37. For every near quota vector $q$ expand the complete opposite atlases at all ordered quotas summing to $85-q$ coordinate by coordinate. For equal sizes keep one quota order and try both assignments to the near sheets. In the mixed case also try both assignments. The domains include the full group of coordinate permutations and translations.

Write $N_0,N_1$ and $F_0,F_1$ for the ordinary sheets on the two sides. Choose matchings of sizes $a,b$ in $N_0\cap F_0,N_1\cap F_1$ respectively. The 85 required crossings along $i$ can omit only 43 sites. On each matching edge at least one endpoint must be omitted. Hence $a+b\le43$. The 37 far designated edges require an independent set in $F_0\cap F_1$, so a matching there can have size at most 27.

Let $T$ be the near designated sites left unmatched by both first matchings. Every chosen far designated site of $T$ costs one further omitted $i$ crossing, otherwise its $(h,i)$ square is full. These omissions are distinct and were not charged on matching edges. Outside $T$, a matching of size $c$ in $(F_0\cap F_1)-T$ costs at least $c$ sites. Thus

$$37\le 43-a-b+64-|T|-c.$$

Each rejection is a [Joint73.Refutation.leaf](../../phase73/Joint73.lean). For the last inequality use the two given matchings and the matching outside $T$, each with its own unmatched set as the marked sites. Their marked intersection restricted to the near designated sites contains $T$. No tightness, alternative exposed sets or branching are required here. The four ordinary sheets and the near designated sites already suffice to run this test before the far designated edges or the $i$ crossings have been chosen.

| Far sizes | Quota splits across the five near spectra | Pairs passing $a+b\le43$ | Also passing the bound of 27 | Survive final charge |
|---|---:|---:|---:|---:|
| 131,131 | 802 | 14,101,793 | 755,972 | 0 |
| 132,130 | 507 | 15,968,378 | 955,342 | 0 |

The [primary scan](../../phase73/opposite/check/README.md) starts with a first-sheet cap of 22, tests the second up to at least 20 and increases those caps as allowed by survivors. In particular a pair with first cost above 22 must have second cost at most 20, triggering a complete first-sheet refill if needed. The alternate uses 21 and 21, with the same guarantee. It changes the coordinate encoding, permutation expansion, translations, matching code and GPU prefilter. Its GPU uses only ordinary disjoint greedy edges. Both share the input atlases, domain generator, CUDA transport, cap logic and final charge calculation. The last five columns agree for every quota row. Neither run needed any retries. These native computations are external to the Lean kernel.

## Replay

Work here with Python 3.11 or later, C++20 and a recent x86-64 compiler. The two complete far sweeps require the local CUDA driver and CUDA compiler. The tested host uses CUDA 12.4 and WSL. The fast receipt check does not rerun the matching scans.

    python3 -B ledger.py
    python3 -B inspect75.py
    python3 -B generate.py
    python3 -B cross.py
    mkdir -p /tmp/c75
    gzip -dc ../../phase73/atlas/u{18,19,20,21}.gz >/tmp/c75/130.bin
    python3 -B domain75.py /tmp/c75/130.bin /tmp/c75

Build PTX with nvcc, using a Windows developer prompt if necessary. In WSL set CUDA_INC to the CUDA include directory. Pass the real paths to both PTX files. The inspected binary digests in the receipts describe the builds tested here. The scripts compare the deterministic outputs across builds.

    nvcc -std=c++17 -allow-unsupported-compiler --ptx ../../phase73/opposite/check/kernel.cu -o main.ptx
    nvcc -std=c++17 -allow-unsupported-compiler --ptx simple.cu -o simple.ptx
    python3 -B ../../phase73/opposite/check/fast.py "$CUDA_INC" /tmp/c75/exe
    python3 -B alt.py "$CUDA_INC" /tmp/c75/exe2
    python3 -B prove.py /tmp/c75 /tmp/c75/exe main.ptx b0 b1 b2 b3 b4 m0 m1 m2 m3 m4
    python3 -B prove.py /tmp/c75 /tmp/c75/exe2 simple.ptx b0 b1 b2 b3 b4 m0 m1 m2 m3 m4 --alt

The near generation, physical check, independent near count and domain preparation took 21.56, 0.41, 50.05 and 0.93 CPU seconds respectively. The far per-batch timers total 35.31 and 52.00 CPU seconds, with 37.37 and 53.86 elapsed seconds. Peak child RSS was 574,832 KiB across the scans. GPU memory was not instrumented. These costs exclude earlier atlas generation, PTX compilation and far host builds. The short manifest lists runtime files relative to the `jsp-000102` directory.

## Planning counts for 247

This separate pilot does not rule out the 247/38 branch. Permitted splits are $100+109$ at $k=4$, $101+108$ at $k=5$, and $102+107$, $103+106$ or $104+105$ at $k=6$. The opposite ordinary counts are now 132 and 131. The pilot reconstructs their 48 possible sorted five-column complements at the stated minimum. It adapts the [slot and coloring enumeration](../../phase74/marked128/README.md) to the 128-edge lower prism at $k=4,5$ and positions every eligible 132-edge upper prism. It does not divide pair counts by lower stabilizers.

| Holes $k$ | Compatible placements | Pairs allowing at least 38 joins | Of these, pairs allowing more than 38 |
|---|---:|---:|---:|
| 4 | 168,537,600 | 8,114 | 4,357 |
| 5 | 6,113,600,640 | 173,999 | 73,434 |

These are workload estimates for further verification. Cases with matching size 26 have 9,447 and 215,692 actual 38-site choices respectively. For smaller matchings the output uses a zero join word as a placeholder, **not a graph with the stated quota**. No far pairing was tested in the pilot and none of the three $k=6$ families was searched. The two pilot steps took 45.89 CPU seconds combined.

    python3 -B pilot247.py /tmp/c75
    python3 -B k45.py /tmp/c75
