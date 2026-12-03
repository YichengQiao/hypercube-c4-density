# Five column counts in a 298-edge facet

Consider a square-free subgraph of the eight-cube with 88 edges along direction $h$ and 85 along each other direction. On cutting along some other direction $i$, suppose one facet has 51 edges along $h$, 247 along the remaining six ordinary axes, and 38 along one of these, $j$. Then **each of the other five counts is at least 40, and at most one exceeds 43**. The fourteen sorted tuples still allowed are listed as `pending` in [ledger.json](ledger.json). Their feasibility is open in this calculation. This restriction does not decide existence of a 683-edge graph.

## Reduction and physical coverage

[Phase 76](../../phase76/facet/README.md) and its earlier inputs force 6 and 7 designated holes on opposite sides of $j$. These two six-dimensional prisms therefore have respectively 26 and 25 selected $h$-edges. Their ordinary counts are $(102,107),(103,106)$ or $(104,105)$. On the *opposite* $i$-facet the two sheets normal to $h$ have 131 and 132 edges, in either order, by the bound 132 and their sum 263. They have 47 edges along $j$ in total. There must be 37 designated joins in the opposite facet.

Here is a direct count which ensures the 38 is unique. Split each prism across any of its five ordinary axes $d$. A resulting five-cube with $c$ missing designated edges has at most
$$D(c)=\min(32+4c,40+c-(c\bmod 2),48)$$
edges along its other four directions. There are 32 slots where one can take an edge on either sheet. Taking both requires a missing designated edge at an endpoint, with at most four slots per hole. The second bound uses the five-cube ceiling 56 and the even-column property at 56 ([catalogue check](../../phase68/joint/catalogues.py)). The third uses the four-cube ceiling 24 twice. Maximizing $D(c)+D(k-c)$ gives at most 84 for $k=6$, 86 for $k=7$. The other four directions thus account for at most 170 of 209, proving the desired minimum 39. A single column has at most $16+k$ by the same doubled-slot rule. Thus the individual column ranges are $18$–$22$ and $19$–$23$.

[plan.py](plan.py) repeats the opposite-sheet spectrum calculation of phase 75, using all orders of the two spectra and complementing each sum in 85. Of its 48 tuples with minimum **among all six** equal to 38, sixteen violate the chamber bound. From the 32 remaining we target exactly the union of “another column equals 39” and “two columns reach 44”. The disjoint order of tests is in [ledger.py](ledger.py). No ordering is imposed on two different graphs independently.

* For 128+132 the marked-25 prism has ordinary counts $(21,21,21,21,23)$. Two sums at least 44 are impossible. Subtract every placement of the 23 from the target tuple with the other four contributions fixed at 21 and retain valid ranges. For the smaller prism use the [six-hole generator](../../phase74/marked128/cores.py), based on exhaustive slot losses, proper sheet colorings and the marked hole stabilizer. In the first shape $(18,18,22,22,22)$ its tally shows zero augmentable prisms. In **every other shape** we explicitly enable emission of augmentable prisms too. Maximality is unnecessary. There are 6,144 labeled upper placements per distinguished ordinary axis. The ledger cross-checks the resulting relative masses.
* For 129+131 use all [marked-26 representatives at 129](../../phase74/near129/README.md) and the 131 atlas, preserving the designated column. For 130+130 fix the marked-25 prism first, reversing the two sides of $j$. Both prisms occur in the [130 census](../../phase73/atlas), since their ordinary counts are at least 19 and 20 respectively (for the 105 and 104 totals), and at most 23 and 22. Their designated marks are unique. A sum of 39 requires a 19 in the marked-25 prism, two such sums require two, and two sums at least 44 require two entries at least 22. The independently calculated quota masses in [plan.json](plan.json) are checked also for omitted and zero streams.

Fixing just one prism, [k45.cpp](../../phase75/near/k45.cpp) generates all relative coordinate permutations preserving the requested designation and all 64 translations. Its intersection graph can permit 38 connecting sites only if its matching number is at most 26. The exact test leaves only independence numbers 38 and 39. The tight matching, alternating-tree split in two buckets, intersections of aligned ordinary subsets, and far matchings are unchanged from [phase 76](../../phase76/facet/README.md). In particular every actual set of 38 joins contains one of the retained subsets, and the omission budget for the 85 joins across $i$ is 43. The replacement far bank contains **both complete atlases**, with no restriction on maximum column. Both sheet orders are counted for each ordinary subset. The GPU performs preliminary filtering. Native host code finishes the matching tests.

| Five-count sector, in testing order | Tuples | Relative placements | Pairs passing near matching | Grouped subsets |
|---|---:|---:|---:|---:|
| First two 39,39 | 4 | 1,737,684,096 | 8,603 | 11,361 |
| First two 39,40 | 5 | 2,760,210,816 | 4,327 | 718 |
| At least two counts ≥44 | 3 | 754,992,768 | 1,685 | 413 |
| 39 and at least one even count | 4 | 11,123,693,696 | 23,442 | 2,962 |
| 39 and all five odd | 2 | 51,032,170,240 | 374,925 | 409,267 |
| Total | 18 | 67,408,751,616 | 412,982 | 424,721 |

Among the repeated far placement tests 236,501,019 pass the ordinary omission budget, 3,987,508 pass the whole far matching, and **zero** pass the final induced matching. These counts include overlapping subsets. They are not counts of distinct graphs.

## Verification

With Python 3.11+, run `python3 -B ledger.py` for the inexpensive receipt and mass checks. This reads recorded results. A fresh full run from this directory uses WSL/Linux, GCC with C++20, BMI2 and CUDA. Build the phase-74 GPU host and PTX in a separate directory as in phase 76, called /tmp/g76 below.

    mkdir -p /tmp/mk128 /tmp/tn77
    python3 -B plan.py
    python3 -B ../../phase74/marked128/cores.py /tmp/mk128 --ids 0
    python3 -B twins.py /tmp/mk128 /tmp/tn77
    python3 -B pack.py /tmp/tn77 /tmp/g76
    python3 -B forty.py /tmp/tn77
    python3 -B pack.py /tmp/tn77 /tmp/g76 --forty --reuse
    python3 -B upper.py /tmp/tn77
    python3 -B pack.py /tmp/tn77 /tmp/g76 --upper --reuse
    python3 -B split39.py /tmp/tn77
    python3 -B pack.py /tmp/tn77 /tmp/g76 --mixed --reuse
    python3 -B split39.py /tmp/tn77 --odd
    python3 -B pack.py /tmp/tn77 /tmp/g76 --odd --reuse --slow
    python3 -B ledger.py

The five generation and packing receipts sum to **745.67 CPU seconds**, with a largest recorded child RSS of **541,216 KiB**. Device time and device memory were not separately measured. The last two spectra used 607.09 CPU seconds including a separately started tag 16 whose verified receipt was joined back in. GPU host and PTX hashes match the phase-76 report. Preparation, exploration, compilation of Lean and reading ledgers are outside that sum. The `--slow` option only increases the per-spectrum host timeout. `parity.py` and `forecast.py` concern future workload only.

## Formal boundary

With `Facet76.olean` and its imports in `LEAN_PATH`, run `lean -j 1 Facet77.lean` using Lean 4.19.0. The module compiled in 2.80 s with prebuilt dependencies. `Facet77.unique` proves the minimum 39 directly from physical slice counts and the explicit five-cube `chamberInput`, using propext, Classical.choice and Quot.sound. `Facet77.frontier` gives the minimum 40 and excludes two columns above 43 under `Profile74.Finite`, the two `Facet76.checked` inputs, `chamberInput` and `Facet77.checked`. It additionally inherits Lean.ofReduceBool. The latter input expresses a matching refutation of the actual board for the disjunction tested here. Lean does **not** verify the census completeness, generated placements, GPU filtering, or the conversion of these streams to that input. The paper and native calculations supply those steps. No second full sweep or global UNSAT certificate is claimed.
