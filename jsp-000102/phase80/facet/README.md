# Separation of the smallest ordinary columns on a 297-edge facet

Let a square-free subgraph of the eight-cube have counts $(88,85^7)$ with 88 along $h$. On either side of a cut along an ordinary direction $i$, suppose there are 51 designated edges along $h$ and 246 ordinary edges. **At most one ordinary column can have size 38. If there is a 38 and a 39, all four other ordinary counts must be at least 41.**

This computer-assisted result requires no maximality assumption. The earlier minimum 38 at 246 is used, together with the five- and six-cube catalogue information indicated below. The matching results at 247 and 248 already require at least 39 on all ordinary axes. [Thirteen multisets at 246 containing a single 38](ledger.json) remain open in this work. We make no existence claim for them. General existence at 683 remains open in this calculation.

## Two cuts and four chambers

Write $j,k$ for two further ordinary directions. Let their counts in the facet be 38 and $n$, with $n=38$ or $39$. There are 13 omitted designated edges, called holes. Cutting along both $j,k$ leaves four five-cubes, each consisting of two four-cube sheets and the designated joins. In a chamber with $c$ holes the four remaining counts sum to at most
\[
 D(c)=\min(32+4c,\;40+c-(c\bmod 2),\;48).
\]
Each of 32 slots allows two edges only at a hole, and each hole can enable at most four slots. There are $16-c$ designated edges, and the five-cube maximum is 56 with even column counts. Finally each sheet admits at most 24 edges. This proves the bound. The four capacities sum to at least $246-38-n\ge169$. The only possible hole multisets are $(2,3,4,4)$ and $(3,3,3,4)$, both with total capacity 170. Thus for $n=38$ every chamber is tight, and for $n=39$ exactly one falls short by one.

The outer facet opposite the selected one has $6\cdot85-246=264$ ordinary edges and 37 designated edges. Its two ordinary six-cube sheets must each attain the upper bound 132. Subtract every pair of ordered directional spectra at 132 from the six totals of 85. There are eight eligible multisets with at least two 38s. For a unique 38 and at least one 39, there are six. We test the three also having a third column of at most 40. The other three of these six, and ten without a 39, make up the thirteen open multisets. No ordering is imposed on the sheets independently.

## Enumerating chambers

The group of marked isometries has order $4!\cdot32=768$. It permutes the four remaining axes and translates in all five axes. The measured numbers of orbits and labelled placements are as follows.

| Holes | Tight orbits | Tight placements | One short, orbits | One short, placements |
|---|---:|---:|---:|---:|
| 2 | 66 | 37,440 | 3,341 | 2,532,352 |
| 3 | 72 | 49,920 | 4,409 | 3,379,968 |
| 4 | 17 | 6,336 | 844 | 638,208 |

[rectangle.cpp](rectangle.cpp) marks and expands the [55/56 catalogue](../../phase63/nextfaces/high-five.json). A tight two-hole chamber requires eight doubled slots. Its holes must be at distance 3 or 4, since adjacent holes share a slot and distance-two holes force a full square. Color each remaining slot by its sheet, forbidding a full square in either sheet. [single.cpp](single.cpp) enumerates the two- and three-hole deficient chambers by starting with all potentially allowed copies, then distributing the exact losses in slot multiplicity. It chooses the sheet of each singleton and checks every horizontal square. The four-hole deficient case comes from the 55 catalogue.

[verify.py](verify.py) applies the slot enumeration to all six species, including every hole-set orbit. It compares them as physical marked orbits, so that the near tables can be checked without relying on completeness of the input 55/56 lists. It shares the low-deficit generator for two of the species. The upper bounds, even-column fact and far atlas remain upstream inputs. See [five-cube provenance](../../phase19/catalogue/README.md) and [the 132 atlas](../../phase64/census/atlas132.json.gz).

## Four joining sets

Call the positions of the four chambers $A,B,C,D$ in binary order. A possible set of joins between neighboring chambers is independent in their common graph on 32 sites. A matching of size $m$ limits such a set to $32-m$ sites. The bounds for $AB,CD$ must sum to at least 38, and those for $AC,BD$ to at least $n$. A site cannot occur in all four joining sets, since this would close a $jk$ square.

For the equal quotas, choose a corner incident to the larger bound in both pairs of opposite links. Such a corner exists because the two chosen links meet. Its two bounds are at least 19. Among eligible corners choose one with least chamber root index. Normalize that chamber alone, moving all other chambers together. The two cut axes can be exchanged, allowing enumeration of unordered neighbors. A root is skipped in favor of a lower-index alternative only when a tie permits that other corner to be chosen. Precomputed bounds for ordinary representatives against labelled chambers give the sparse candidate lists. The compositions and inverses of all 768 group elements recover the bounds at arbitrary labelled chambers. This allows repeated configurations.

For unequal quotas, put the unique deficient chamber at $A$ by reflections of the two cut axes. The $AB$ and $AC$ bounds are at least 17 and 18 since the opposite links between tight chambers have bound at most 21, as checked on the full tight bank. Enumerate each possible pair of bounds at $A$. Use the shorter search order to find the regular third and fourth chambers, keeping the axes distinguished throughout. [defect.cpp](defect.cpp) tests index 10. [multi.cpp](multi.cpp) tests 11 and 12 together and caches mandatory sites after the same isometry. The tested domain is fixed by the six-bit selector 6, which picks bits 1 and 2. All 8,594 deficient representatives are considered.

For each aligned quadruple, enumerate every split of 38 and $n$ among the links allowed by the bounds. On a tight link, every site that can be left unmatched by a maximum matching is mandatory. Indeed an independent set attaining the matching bound uses every unmatched site. Starting at unmatched sites and taking pairs of alternating steps gives witnesses by reversing the path. Three mandatory sites at the same address prohibit use by the fourth link. Recompute on the remaining sites. If an address is exposable in all four current matchings, at least one link with slack must omit it. Branch on all such links, lowering the corresponding matching bound by one. At each terminal retain just the known mandatory sites. A true near facet contains at least one exported subset. The [physical audit](physical.cpp) rechecks all exported subsets in actual seven-dimensional coordinates, including all squares and the four uncut column counts. It finds 462,516 subsets already meeting all six counts, with repetitions.

## Opposite sheets and the last 44 pairs

The far tests use the phase-78 host with the complete 132 bank, threshold 264 and binary input. In each of the two corresponding ordinary sheets a common matching of size $m_b$ forces $m_b$ omissions among the 128 possible joins across $i$. Hence $s=43-m_0-m_1\ge0$. At least one matching has size at most 21, so the first pass on both orders is capped at 21. A second pass raises the other cap to 43 minus the smallest opposite size found under 21. Among the pairs with enough room, the far common graph $J$ must allow 37 independent designated sites. Let $W$ consist of the sites of near designated edges unmatched by both ordinary matchings. A chosen far designated site in $W$ costs one more omission. Thus
\[
 37\le s+|W^c|-\nu(J[W^c]).
\]
The matching sizes used are lower bounds on omissions. Adding any missing ordinary near edges preserves already exhibited obstructions.

| Near counts tested | Quadruples with enough joins | Exported subsets | Ordinary fit | Far fit | Induced test passes | Final passes |
|---|---:|---:|---:|---:|---:|---:|
| At least two 38s | 16,596,540 | 392,102 | 50,601 | 8,429 | 0 | 0 |
| 38,39,39,42,44,44 | 11,704,473 | 42,997 | 16,996 | 2,370 | 0 | 0 |
| 38,39,40,41,44,44 | 60,294,442 | 332,114 | 783,514 | 78,325 | 44 | 0 |
| 38,39,40,42,43,44 | 250,651,368 | 1,616,712 | 339,644 | 46,621 | 0 | 0 |

The triple-38 sector independently yields zero quadruples before any far tests. All counts may include repetitions. The [44 residual cases](tickets.json) omitted every 38-axis join in the subset. [tail.py](tail.py) rebuilds their physical graphs and uses an independent Python augmenting-path matcher. First remove each site that already violates the displayed inequality if selected. A matching on the remaining sites of the 38-axis common graph bounds the count by 24 for 36 tickets. For the other eight, branch on including or omitting a site also admitting the parallel far edge. Including it removes its common-graph neighbors and decreases the residual target. Matching bounds and the same omission test on the growing near graph close every branch in at most 60 nodes per ticket. The negative entries in [refined.json](refined.json) give counts of visited nodes. Both far programs emitted the same physical tickets.

## Reproduction and trust

Run these commands from this directory.

    python3 -B replay.py
    python3 -B replay.py --full

The first checks the small ledgers, enumerates spectra and resolves the 44 tickets. The second regenerates chamber data, all boards and the far elimination on CPU, comparing input/output digests and deterministic statistics. It needs Python 3.11+, GCC C++20 on x86-64 with AVX2 and BMI2, and Linux or WSL. No GPU or Python packages are required. For both GPU and CPU sweeps use `--device` instead of `--full` with nvcc available and `CUDA_INC` set to the CUDA header directory. `CAP_SECONDS` adjusts the timeout per process for slower machines.

Both entire far runs were executed, comparing all exact per-row statistics. The CPU uses a separate greedy prefilter and the CUDA version additionally finds short augmentations. They share the atlas, exact host matcher and last inequality. The largest CPU sector used an AVX2 evaluation of two initial greedy matchings, also compared to scalar code on a fixed sample. The geometric enumeration of quadruples was not independently reimplemented. The ledgers contain deterministic output hashes and timings. The scripts were run in parts during development. The new driver composes the same commands.

Recorded calculations took **483.90 CPU seconds**, **492.71 summed wall seconds**, and at most **341,204 KiB** RSS for one process. The full CPU far runs took 141.75 CPU seconds. GPU-associated runs took 12.27 summed wall seconds inclusive of host work. Device-only time was not measured. Trial runs, extra compilation and additional smoke tests are outside the reported sums. The scratch directory occupied 282 MiB. No paid resources were used.

`lean -j 1 Facet80.lean` with the earlier imports built under Lean 4.19.0 took 1.81 wall seconds. `Facet80.sortedHoles` reduces the numerical chamber cases in the kernel. `Facet80.unique` and `Facet80.gap` give the physical implications under the named external matching inputs `Facet80.checked 38` and `Facet80.low39` and earlier finite hypotheses. They inherit Lean.ofReduceBool alongside the standard axioms. The native matching results, atlas-to-board coverage and leaf certificates are not formalized end to end. The corresponding leaves use the two ordinary matchings and the far matching on the complement of $W$, marking only free sites in $W$.
