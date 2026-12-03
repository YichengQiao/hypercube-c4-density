# Comparing deletion roles across equally short repairs

Assume a square-free 683-edge graph on the eight-cube has 57 even-occupancy squares, distance 15 from the fully odd labellings, and least directional incidence five. Suppose it admits a fifteen-edge repair avoiding a minimizing axis with five edits on one of its two shores. Under these assumptions the five-edit shore must have **18 or 20 even squares**. The excluded family is independent of the direction profile. The calculation uses earlier computational inputs and native enumeration. No existence assertion is made for the two remaining counts.

## What is enumerated

Write $a$ for the number of even squares wholly on the five-edit side. The other shore carries ten edits and $52-a$ even squares. The two words differ on exactly five horizontal slots, hence the five slots on the first side also occur on the second. Copying a repair of length $k$ on either side gives a repair of length at most $2k+5$, so both side distances are at least five. The five-edit word is shortest on a seven-cube and has degree at most three. The other word has degree at most four since the whole repair is shortest. The [earlier low-defect bound](../../phase81/five/README.md) gives $a\ge18$. Also $a\le30$ and $a$ is even.

We regenerate the [phase83 nested enumeration](../../phase83/nested/README.md) with weights 52 horizontally and 57 overall, including all five-element subsets of the ten-edit side. Only literal transformed square patterns are identified. A representative word is itself a shortest repair for any surviving realization of its parity pattern, by the distance bound. Incomplete tie breaking can retain duplicates. The counts here are counts of processed charts, without a claim of exact orbit counts.

## Two inexpensive filters

Fix the target $G$, an odd source $H$, and $W=G\triangle H$. Write $M=H\setminus G$ for deletions, $A=G\setminus H$ for additions, $U=H\cup G$, $r=|M|$ and $q(d)=(d-5)(d-6)/2$. Use the prior lower bound five on the number of edges needed to meet all empty squares and the universal minimum distance of fifteen at size 683. In particular $5\le r\le7$, and each deletion must privately cover at least two full squares of $U$ by the [restoration argument](../../phase80/connected/README.md). The odd source has $668+2r$ edges and pays total vertex charge $22-3r$ on **each** bipartition side. The union has no empty squares, and its full-square count satisfies

$$F_U=1+3r+Q_U+O_U,$$

where $Q_U$ is its vertex charge and $O_U$ counts opposite-pair squares. Every full square must contain a deletion and an odd number of additions. Let $T$ be any list of distinct such candidates containing all actual full squares. The combined budget for vertex charges, opposite pairs and candidates failing to be full is $|T|-1-3r$.

For each addition $e=xy$ consider just the $t$ candidates on which it is the sole addition. Let $b$ be the actual number of these that are full. Write $u,v$ for the source degrees and $X,Y$ for the incident addition counts at the endpoints. There are $b$ transverse directions with both source arms present, since oddness forces the opposite edge to be present when both arms are. Thus $u+v\le7+t$. Exactly $7+b-u-v$ directions lack both arms. Oddness again requires the opposite edge. At most $X+Y-2$ of these squares acquire an arm in the union. All the others become opposite-pair squares containing this sole addition. Therefore unused candidates and opposite-pair costs pay at least

$$\max(0,t-u,t-v,9+t-u-v-X-Y)$$

for this edge. There is no double counting across additions within either cost category. A square can contribute to both categories when both costs occur. Distribute the even and odd endpoint charges and the union charges evenly over incident additions, assigning fractions $1/X$ and $1/Y$. Multiply by 12 to clear denominators. [cost.inc](cost.inc) minimizes each contribution over possible integer source degrees with six nonnegative price vectors from phase84. If the summed minima exceed the corresponding budgets, discard the role.

Every vertex with four incident edits gives a second repair of length 15 by complementing the source star. All other edited slots have **the same deletion roles** in both representations. If $m$ deletions lie at this vertex in the first word and $k$ in the second, the source degree there is $4+m-k$, and the first union degree is $8-k$. The second word's incident deletions are absent from the first union. Remove any candidate using one of these edges and recompute the bounds with the center degree fixed. If the center has no addition, pay its own charge separately. When $r=5$, every deletion has a private empty target square. On a deleted center spoke this square contains exactly one edit and a second center spoke deleted in the other chart. Check both orientations of these tests. A surviving first role requires at least one compatible second role at **each** center. Distinct centers may use different witnesses.

[Sole87.lean](Sole87.lean) proves the arithmetic bound over seven labelled directions in `Sole87.price`, using a per-direction truth table and list summation. Lean 4.19.0 reports propext, Classical.choice and Quot.sound. The correspondence to a graph, the allocation of costs to distinct squares, the tied-star propagation, previous bounds and complete searches remain outside this kernel check.

## Reproduction

Use Python 3.10+ and GCC C++20 on Linux or WSL, keeping the earlier source tree. The [phase84 filters](../../phase84/nine/) and [earlier field worker](../../phase80/connected/) are reused. Source builders in this directory write only into temporary directories. Run here.

    python3 -B replay.py --summary
    python3 -B replay.py
    python3 -B replay.py --classic
    python3 -B replay.py --pilot
    lean Sole87.lean

The default regenerates all complete groups. To run a subset, use `--grid` for 22 or `--small` for 24 through 30. The classic check bypasses both new filters for the latter groups but shares their geometry and field engine. The pilot uses regularly spaced seeds from the ten-edit side, with complete outputs in [sample.gz](sample.gz). A field decision at a depth limit is always retained if feasible. The second limit is 48.

## Results

At 22 the 15,983 seeds produced 1,184,487 raw charts, 1,175,967 after the elementary checks and 909,272 after grouping. [grid.gz](grid.gz) records ordered blocks of at most 8,192 rows with hashes of their input roles and field outputs. The new filters leave 1,225,188 roles on 177,520 charts. The field search visited 4,436,552 nodes at depth limit 24, then 77,949 more nodes to reject the remaining 41 roles. All second-pass words and role masks are in the receipt. Run time including compilation was 137.65 CPU seconds, with reported peak child RSS 243,672 KiB. Only one full run at 22 was performed.

[small.json](small.json) gives 45,245 charts at 24, 845 at 26 and none at 28 or 30. All 63,842 remaining roles fail by depth 24. The [alternative check](classic.json) starts with 1,544,571 roles and reaches the same conclusion. The runs took 16.40 and 21.65 CPU seconds including compilation.

The [pilot](pilot.json) covers 34,732 charts. The original filters leave 1,034,136 roles on 34,039 charts. Sole-addition prices leave 878,795 on 33,613. Intersecting the tied stars leaves 45,037 on 8,167. The field worker rejects all after retrying two cases. Only the 3,780 rows with $a=20$ in this sample add coverage beyond the complete groups. Their exclusions should not be extrapolated to unsampled rows.
