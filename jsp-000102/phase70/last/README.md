# A 300-edge near section beside a 13-hole side

Consider an eight-cube with one heavy column of size 88 and seven ordinary columns of size 85. Suppose that a side of ordinary cut i has 12 heavy holes and 248 ordinary edges, and a side of another ordinary cut j has 13 holes. **The configuration is impossible** by the checks here and the separate [105+112 check](../next/extra/). A hole is an address at which the heavy edge is absent. Every argument uses actual coordinate squares. No periodicity is imposed.

## The four rooms

The complete [300-edge near catalogue](../../phase69/near248/) has 74 representatives. In each, every ordinary cut divides the holes 6+6. Orient the sides and name the four six-dimensional rooms as follows. Lowercase counts refer just to the five ordinary axes other than i and j.

| | j side with 13 holes | Opposite j side |
|---|---|---|
| Near i side | A, 6 holes | B, 6 holes |
| Far i side | C, 7 holes | D, 21 holes |

Let z be the number of j-edges in the near side. Its catalogue gives z in {40,42,44}. The [quarter bounds](../../phase69/quarter/) give a,b ≤ 104, c ≤ 107, d ≤ 112. Since a+b = 248−z and a+b+c+d = 425, we have c+d = 177+z. Thus z=44 is impossible. For z=42 we must have (c,d)=(107,112). For z=40 we have a=b=104 and (c,d)=(107,110), (106,111) or (105,112). This directory covers the first three cases with c≥106. The last case is separate.

Cut every room along the heavy direction. Write A₀,A₁ for its two five-dimensional sheets and similarly for B,C,D. Since there are 25 heavy edges in C, it has 131 or 132 edges overall. Use the [six-cube atlas](../../phase64/censuscheck/) with **every** size-25 axis marked. There are 482 marked 131-edge roots and four marked 132-edge roots. In the coordinate frame of C we try every near representative, every ordinary j of the stated size, and both choices of near j side. This gives 448 initial choices for z=40 and 288 for z=42. All 120 permutations and 32 translations of the remaining five axes, together with the global exchange of the heavy sheets, are allowed. The whole near side is moved consistently. The two choices of j side and the sheet flip absorb possible reversals of the marked coordinates. All directional quotas transform together with their edges.

## Matching costs

An edge common to the near and far i sides prohibits selecting both i-joins at its endpoints. A matching of these edges therefore costs at least one absent i-join per matched edge. The total budget is 128−85=43. Any matching suffices for a lower bound. We check the produced matching for disjointness and membership, or build it greedily from directions while removing used endpoints. We may add costs on disjoint vertex sets. We may also omit any common edges.

For instance, one may count a matching on the entire A–C overlap, including shared heavy edges, and two separate matchings on B₀–D₀ and B₁–D₁. Without knowing Dₛ, the last loss is at least |Bₛ|+|Dₛ|−100. Indeed these two sheets and their i-joins make a six-cube with at most 132 edges. On 96 vertices we can replace the cost on A–C and the cost on Bₛ–Dₛ by a single matching, also counting the common j-edges between these blocks. The cost in the remaining 32 vertices still adds. At no point do we add overlapping costs.

## The 42-edge marked direction

Both D sheets have 56 edges. Apply all signed permutations to the 11 saturated five-cube representatives, yielding 10,160 distinct labelled graphs. For each marked C root and each of its sheets, test every possible D sheet by matching inside the sheet overlap. The bounds on available j-joins in the two far sheets are 21 and 22. They must add to 85−42=43. Only choices hitting both bounds can work. The second sheet has a unique D choice in each root. The spectra of the five remaining columns leave 137 ordered pairs of sheets across the four roots.

The near versus far quota test leaves 2,629,632 near placements with at least one compatible pair. Charging the entire A–C overlap and the scalar bounds in both B–D blocks leaves 231,320 placements. Charging B₁–D₁ by its physical overlap leaves 492 pair tests. Charging the last overlap excludes them all.

## The 40-edge marked direction

The far side must have 262 ordinary edges. Its heavy sheets are six-cubes of sizes 131+131 or 132+130, in either order. Extend a given C sheet by trying every six-cube atlas representative of the required high size, every marked j-axis, both choices of base and every signed permutation in the base. Require exact equality to the given C sheet. This enumerates all possible labelled extensions, retaining their j-joins and D sheet. The procedure shares the atlas projection and extension routine with [deg/extend.cpp](../deg/extend.cpp).

In 131+131 match the two D sheets to the required five directional sums. In 132+130 enumerate only the size-132 extension and subtract its D quotas. If the other D sheet has 55 or 56 edges, its sorted quotas must occur in the [high five-cube table](../../phase63/nextfaces/). For 54 edges each quota is at most 16 and at least 54−2·24=6. Any pair contributes at most 8·3=24 and at least 54−4·9=18. The 130-edge layer is otherwise free. These screens permit extra cases.

| c,d | Placements with a compatible extension | After A–C cost | 132+130 candidates before / after 96-vertex check | 131+131 before / after 96-vertex check |
|---|---:|---:|---:|---:|
| 107,110 | 9,154,560 | 1,431,943 | 7,931 / 4 | 2,832 / 0 |
| 106,111 | 163,332,096 | 525,210 | 36 / 0 | 0 / 0 |

The first two counts are placements. The subsequent counts are individual labelled extensions at those placements. The four lines marked `open` in `mixed448.json` retain the root, near index, map, flip, sheet and remaining budget. The last block is allowed respectively 4,3,3,4 missing i-joins, exactly its scalar lower bound. This forces 132 edges on the corresponding six-cube and 28 or 29 selected i-joins. Every direction in the 132-edge atlas has at most 25 edges. Both `mixed.py` and `summary.py` check this final contradiction.

## Short replay for all three cases

`python3 -B fast.py` checks all three cases by a second enumeration. It shares the high-cube atlas, the near representatives and the C-extension routine. Its placement and matching computations are different. It generates all labelled near edge sets with j fixed to direction 5, the heavy axis fixed to 6, and the first five counts in sorted order. It removes identical labelled edge sets. The number of graphs in each bank appears in `fast.json`. This ordering loses no joint placement. Given a far chart and the required near counts in its frame, sort the five remaining axes jointly in both graphs to put the near counts in bank order. Ties can use any deterministic order since every near image of the sorted spectrum is in the bank.

For both z values, split the 262 ordinary edges of the far side into 131+131 or 132+130. Generate complete extensions in the first case, and every possible single 132-extension in the second case, using the five-count screen described above. In the second case try every distinct permutation of each sorted near spectrum to determine the required D counts. In the first case the two known extensions determine the counts. Drop the unknown D heavy edges. If a 130-layer is required, also drop its unknown D sheet and its j-joins.

In the 132+130 case the retained edges avoid the 32 vertices of the unknown D sheet. In this block, with m i-joins missing, the sum of the ordinary counts in the opposing B and D sheets is bounded above by the sharp quarter capacity C(m). For m from 0 to 12 its values are 80,85,90,95,100,101,104,107,108,109,110,111,112. Thus the least index permitting the required sum is a valid lower bound on missing joins, even when m exceeds 12. Add this bound to the greedy matching size on the retained vertices. In the 131+131 case only the matching cost is needed.

The greedy matching takes the common edges in one direction whose endpoints are both still unused. Edges in one direction already have disjoint endpoints. Using a 128-bit word for the lower endpoints, remove addresses in the used set and those whose shift by the direction length is used. Mark both endpoints of the remaining edges. The number of marked addresses divided by two is the matching size. We start with three fixed orders of directions, and if necessary try all orders. The test never assumes the matching is maximum.

| c,d | Far layers | Far entries | Labelled comparisons | Requiring a fourth or later ordering |
|---|---|---:|---:|---:|
| 107,112 | 132+130 | 38 | 2,752,512 | 2 |
| 107,110 | 132+130 | 704 | 44,752,896 | 240 |
| 107,110 | 131+131 | 13,008 | 1,250,426,880 | 0 |
| 106,111 | 132+130 | 2,190 | 136,593,408 | 316 |

The other two rows with 131+131 have no compatible pair of extensions. All 1,434,525,696 comparisons cost at least 44 missing joins. The count includes repeated far geometries and placements. This audit needs no augmenting paths or terminal case analysis. It took 17.813 CPU seconds and 18.543 elapsed seconds with maximum child RSS 339,128 KiB, including compilation.

## Detailed replay

From this directory on Linux or WSL, use Python 3.10+ and GCC with C++20.

    python3 -B check.py
    python3 -B mixed.py
    python3 -B mixed.py --C 106
    python3 -B summary.py

The full runs used 4.568, 20.292 and 129.200 CPU seconds respectively, including compilation. The two 40-edge runs used 21.337 and 130.266 elapsed seconds. The first 40-edge receipt predates the added short-circuit greedy test, which skips placements already excluded by a disjoint matching. The read-only commands compare the deterministic results. `summary.json` locks inputs and gives totals. The summary is a consistency check on the full receipts. The smaller `--count` or `--last` trial receipts have no role in the proof. These computations are native enumeration, using the completeness of the preceding catalogues and the stated low-dimensional bounds. They make no claim of a Lean proof of the matching enumerations.

