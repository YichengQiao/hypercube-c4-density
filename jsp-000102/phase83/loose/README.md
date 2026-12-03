# Excluding three counts of 40 beside a count of 38

Consider a square-free eight-cube graph with 88 edges along a distinguished direction and 85 along each other direction. Fix a facet normal to an ordinary axis $i$ with 51 distinguished and 246 ordinary edges. Suppose a column $j$ in this facet has 38 edges.

* **At most two other columns have 40 edges.** This removes $(38,40,40,40,44,44)$ from the [ten remaining spectra](../../phase81/q4/ledger.json).
* **If the ordinary counts on the facet are all even, the two sides of $j$ have six and seven missing distinguished edges.**

These are computer-assisted restrictions. The nine other spectra have no existence guarantee. The unrestricted 683-edge problem remains open.

## Splitting the facet

Write $q$ for the sorted six ordinary counts. The [earlier table](../../phase82/forty/ledger.json) numbers the three even spectra as follows.

| Index | Counts |
|---|---|
|0|38,40,40,40,44,44|
|2|38,40,40,42,42,44|
|7|38,40,42,42,42,42|

For an even tail the earlier lower bound of 40 and the slot upper bound $32+13=45$ also give this list directly from the total of 246. The full ten-spectrum ledger contains only one row with three counts of 40.

Cut the facet along $j$. Call the two six-cubes prisms. Orient them by increasing number of missing distinguished sites. The [four-chamber result](../../phase82/forty/TIGHT.md) applied to any 40 column allows at most eight holes in either prism. Their hole counts therefore split as 5+8 or 6+7. The five ordinary axes inside the prisms have $246-38=208$ selected edges in total. By the [prism capacities](../../phase69/quarter/README.md), their two counts must be

| Holes | Ordinary counts |
|---|---|
|5+8|100+108 or 101+107|
|6+7|101+107, 102+106, 103+105 or 104+104|

We check both 5+8 cases for each even spectrum, and all four 6+7 cases for index 0. For 6+7 at 101+107, the prism with 25 distinguished and 107 other edges attains 132. Its ordinary counts are 21,21,21,21,23 in some order. In the other prism each column has at most $16+6=22$ edges. Thus two counts of 44 cannot occur.

## Complete prism domains

In the 5+8 split, the second prism has 24 distinguished edges and total size 131 or 132. In 6+7 the second has 25 distinguished edges. At 102+106 it has size 131. At 103+105 we use the [129 census with column size 26](../../phase74/near129/README.md) and the [130 census](../../phase73/atlas/). At 104+104 we use the [421 first prisms with column size 26](../../phase73/min37/prisms.json.gz). The [131 and 132 censuses](../../phase64/censuscheck/README.md) and the prior 129/130 completeness arguments are external inputs.

For the other prism domains use the multiplicity search of [phase74](../../phase74/marked128/README.md). A slot on the five-cube can be double only when it meets a hole. Start at these capacities. If a square has total multiplicity above six, decrease a slot of that square, branching by the first decrease. Once no such square remains, distribute any residual decreases to attain the exact count. When every slot of a square is nonempty, the single slots must represent both sheets. This coloring rule is necessary and sufficient for both sheets to be square-free. The generator retains every coloring up to the stabilizer of the hole word and sheet interchange, **including prisms with addable edges**. Separate weighted runs without coloring symmetry reduction verify the labelled populations. For 102 with six holes we check against the previous labelled census.

For five holes, each ordinary count is at most 21, and four counts sum to at most 82 by splitting into two chambers on the omitted axis. For six holes these bounds are 22 and 84. Subtracting every ordered opposite prism spectrum before sorting covers the permitted low counts. For the new seven-hole domain at index 0, a count smaller than 22 must pair to 40 since the six-hole prism contributes at most 22. Its holes must then split 3+4 by the chamber bound. The filtered seven-hole search returns 268,816 marked classes.

Normalize the generated prism. For the other prism try every role of the marked count, then all $5!\cdot64$ permutations of the ordinary directions and translations. Deduplicate identical images. No extra division by the stabilizer of the fixed prism is made. Both prisms and both sides of every 40 cut must meet the 2–4 hole bounds. The program checks addability in each prism directly in all six directions. An addable edge requires its parallel edge in the other prism and both joins along $j$. Otherwise the facet could accept the edge and one far edge in the same direction could be removed. Removing the far parallel copy when selected prevents the only possible new square across $i$. The resulting graph would have 52 distinguished edges or 247 ordinary edges with 38 still present, excluded by [phase72](../../phase72/README.md) and [phase79](../../phase79/facet/README.md).

The 38 joining sites must be independent in the common prism graph. Force the required sites, reject adjacent ones and ban their neighbors. A matching in the remainder and the banned sites together cost at most 26 omissions. At equality, every exposable site must be used. With slack, the [alternating forest cover](../../phase76/facet/README.md) can strengthen partial boards. Each disjoint odd tree loses a unit if a site whose removal admits a perfect matching is omitted. The code checks these perfect matchings, partitions the trees into buckets and tries every subset that can omit as many buckets as the slack permits. Mandatory sites are retained.

## Complete opposite check

The ordinary sheets opposite the selected facet each have 132 edges. Their aligned counts sum to $85-q_d$ in every direction. Try all labelled placements in both orders. Two near/far common-sheet matchings of sizes $a,b$ require $a+b\le43$. The two far sheets must allow 37 distinguished sites independent in their common graph $J$. If $T$ is the set of near distinguished sites exposed by both first matchings, every far designated site in $T$ costs a further outer omission. Require $37\le43-a-b+64-|T|-\nu(J-T)$. These tests are valid on any mandatory subset of the near graph.

| Index | Holes | First ordinary total | Paired prisms after matching | Tested boards | Far pairs before final test | Pass |
|---:|---|---:|---:|---:|---:|---:|
|0|5+8|100|0|0|0|0|
|0|5+8|101|12|12|0|0|
|2|5+8|100|19,471|19,471|64,762|0|
|2|5+8|101|17,019|17,463|178,503|0|
|7|5+8|100|8,010|8,010|219,451|0|
|7|5+8|101|75,616|81,628|507,929|0|
|0|6+7|102|285|285|128|0|
|0|6+7|103|7,550|8,062|216,188|0|
|0|6+7|104|45,027|54,126|682,262|0|

The nine columns of [ledger.json](ledger.json) give first ordinary count, index, quota-compatible placements, paired prisms, tested boards, boards already at quota, far pairs passing the first matching budget, far pairs also passing the 37-site test and final passes. Counts include repetitions. The 12 boards archived in n101-0.bin.gz all represent actual 297-edge facets. Each binary record contains a 64-bit unsigned hole word followed by six 32-bit ordinary words for each sheet, all little endian. The first five axes are sorted by total count and axis 5 is the cut $j$. Delete the varying coordinate from the six-bit address to index an ordinary bit. When the joining mask is partial the desired quota of 38 is unchanged.

## Reproduction

Run on Linux or WSL with Python 3.11+ and GCC C++20, BMI2 and AVX2.

    python3 -B check.py
    python3 -B check.py --far
    python3 -B check.py --full

The first command checks the placement mass by a separate orbit-volume calculation and validates the expanded physical boards, hashes and receipts. It took 6.36 CPU seconds and 9.31 elapsed seconds, peaking at 340,988 KiB. The second repeats all opposite matching tests on CPU. The third also regenerates the prism domains and near pairings. The original sweeps ran in stages. The full commands omit the completeness proofs of prior censuses. No GPU is required for these commands.

The timed prism generation and labelled counts took 57.62 CPU seconds. Near pairings used 941.09 CPU seconds. The opposite tests took 25.38 CPU seconds, including host work during GPU use. Six GPU-assisted tests together took 25.95 elapsed seconds. Maximum recorded child RSS was 398,880 KiB. These costs exclude preliminary pilots, one unfinished 35-second run without forest strengthening, separate compiler invocations and subsequent checks.

The CPU and GPU runs also agreed on the semantic counters for 257 evenly spaced rows in each of the 103+105 and 104+104 cases. See [sample.json](sample.json). To repeat the CPU sample with a fresh tool build use `python3 -B check.py --sample`. Full CPU cross-checks of those two cases were attempted with time limits of 19 and 45 seconds respectively and did not finish. The evidence from the GPU-assisted sweeps covers the complete domains.

    lean -j1 Five83.lean

Use Lean 4.19.0 with LEAN_PATH containing Forty82 and its dependencies. Five83.sixSeven, Five83.twoTotals and Five83.noExtreme are physical implications conditional on explicit capacity, chamber and census premises. Enumeration and its correspondence to the blocked predicates remain external. The three axiom reports list propext, Classical.choice, Lean.ofReduceBool and Quot.sound. These theorems do not embed the native proofs.
