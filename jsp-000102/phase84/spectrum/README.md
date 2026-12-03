# A 38-edge column splits thirteen holes into 5+8 or 6+7

Let a square-free eight-cube graph have directional counts $88,85^7$. On a facet normal to an ordinary direction $i$, suppose there are 51 distinguished and 246 ordinary edges. If another direction $j$ has 38 edges in the facet, **each side of $j$ has 5 to 8 missing distinguished edges**. This applies to all nine surviving spectra. The stronger [6+7 result for even counts](../../phase83/loose/README.md) remains valid. The new restriction does not remove additional entire spectra.

## The last two spectra

The two prisms obtained by cutting along $j$ have 13 holes and 208 ordinary edges combined. [The capacities](../../phase69/quarter/README.md) exclude fewer than four holes on either side since $95+112<208$. If any other count is 40, [each chamber](../../phase82/forty/TIGHT.md) from the two cuts has at most four holes, so each prism has at most eight. Otherwise all five other counts are at least 41. The [earlier spectrum table](../../phase81/q4/ledger.json) then gives two choices.

| Index | Ordinary counts |
|---|---|
|8|38,41,41,41,42,43|
|9|38,41,41,42,42,42|

Suppose the split is 4+9. The two ordinary totals are bounded by 100 and 109. Their sum of 208 requires 99+109 or 100+108. Each of the five counts in the smaller prism is at most $16+4=20$. Thus at total 100 all five are 20, and at total 99 just one of the five is 19.

## Coverage

Use the [multiplicity and coloring enumeration](../../phase83/loose/README.md) with four holes out of 32 sites. Start with the slot caps, branch on necessary losses in each square, distribute any spare losses, and color each single slot. Where a square has no empty slot both colors must occur. All graphs enter, including prisms with addable edges. This gives 28,720 marked classes with 99 ordinary edges and 209 with 100. In the larger prism the 23 selected distinguished edges raise its size to 132 or 131, respectively. Try each possible marked axis in the complete [131 and 132 catalogues](../../phase64/censuscheck/README.md).

For the 99 branch fix the smaller prism up to marked isometry. For the 100 branch fix an arbitrary eligible larger prism and its marked axis, allowing repeated presentations. Move the other prism through all marked isometries and retain every distinct position meeting the five quotas up to permutation. A separate sum of labelled orbit volumes in verify.py checks the placement counts in both orders.

The inherited [exchange restriction](../../phase79/facet/README.md) and [distinguished bound](../../phase72/README.md) force both $j$ joins and the parallel mate for each edge addable inside either prism. The 38 joins must be independent in the common graph of the adjacent prisms. Use [matching, alternating forests and the opposite-sheet tests](../../phase83/loose/README.md) unchanged. Early outputs are mandatory subsets with the true target of 38. Both opposite ordinary sheets have size 132. Their quotas must add to 85 minus the near count in each direction. Their common graph must admit 37 independent distinguished sites. The outer crossing budget is 43 omitted sites. The last test charges additional omissions for opposite distinguished sites simultaneously exposed by both ordinary matchings and marked on the near facet.

| Index | First total | Placements | Eligible pairs | Boards | Pass before last test | Final |
|---:|---:|---:|---:|---:|---:|---:|
|8|99|8,911,011,840|184,477|258,120|774|0|
|8|100|7,238,031,360|113,680|146,484|404|0|
|9|99|352,911,360|404|404|4|0|
|9|100|730,199,040|9,312|9,696|286|0|

Counts include repetitions. The [ledger](ledger.json) inserts the number of boards at full quota and the number of opposite pairs passing the ordinary budget just after the board count. The full-quota boards are actual seven-cube examples. Compressed input streams follow the 56-byte little-endian format in phase83/loose. Direction 5 is $j$, direction 6 is distinguished.

## Verification

Use Python 3.11+ and GCC C++20 with AVX2 and BMI2 on Linux or WSL.

    python3 -B verify.py
    python3 -B verify.py --far
    python3 -B verify.py --full

The first checks the independent placement masses, compressed hashes and receipts. It reconstructs and checks all 414,704 partial boards against the physical squares and quotas. It took 5.98 CPU seconds, 10.10 elapsed seconds and 341,044 KiB peak RSS. The second also repeats all opposite tests on CPU. The third regenerates the four-hole banks and prism pairings as well. The recorded full computation ran in stages. Building the two prism banks took 6.11 CPU seconds. The pairings and opposite tests took 353.74 CPU seconds including host work for three GPU-assisted groups. These three took 5.67 elapsed seconds combined. All four opposite sweeps were then repeated with the CPU-only filter and the same semantic stream hashes, using 32.58 CPU seconds and 32.88 elapsed seconds with prebuilt tools. Peak recorded child RSS in the original stages was 398,960 KiB. These totals exclude the separate pilot, compiler setup and subsequent ledger checks.

    lean -j1 Split84.lean

With Lean 4.19.0 and LEAN_PATH containing Forty82 and its dependencies, Split84.sides checks the physical implication. It assumes the given prior finite hypotheses, capacity inputs and the two new blocked predicates, one for each allocation. The catalogue coverage and enumeration are external. Printed axioms are propext, Classical.choice, Lean.ofReduceBool and Quot.sound.
