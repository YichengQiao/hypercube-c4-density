# The opposite 301-edge facet

Use the [51+246 setting](README.md). The far facet has 37 distinguished edges and 264 others. Each of its two ordinary six-cubes must attain the extremal size 132. For seven of the nine spectra, the table gives **exact counts of isometry classes of square-free far facets**. There is no extension requirement in the census. In particular no row asserts that an eight-cube extension exists.

| Index | Near counts after 38 | Sheet pairs | Pairs supporting 37 joins | Facets | Minimum number of toggles to all odd, over individual facets |
|---:|---|---:|---:|---:|---|
|1|40,40,41,43,44|159744|112|128|2 or 4|
|3|40,40,42,43,43|130560|66|99|2, 4, 6 or 8|
|4|40,41,41,42,44|301056|158|184|2 or 4|
|5|40,41,41,43,43|49152|39|77|3|
|6|40,41,42,42,43|380928|216|281|2, 4 or 6|
|8|41,41,41,42,43|98304|74|161|3 or 5|
|9|41,41,42,42,42|110592|84|91|2 or 4|

The two all-even spectra, indices 2 and 7, are outside this census. For these the labelled pair mass divided by the group order already gives lower bounds of 12,338,496 and 6,590,592 pair orbits before the matching test.

## Coverage and exact multiplicities

Let $q$ be the ordered six near counts. Generate both far sheets from the [132 catalogue](../../phase64/census/atlas132.json.gz). For each quota split $u+v=85-q$ sort the list of pairs $(u_i,v_i)$ and compare it with the sorted list after interchanging sheets. This is a complete invariant of the quotas, since each pair determines its $q_i$. Normalize the first graph by translations and permutations fixing both quota vectors. Try every labelled position of the second. Every sheet-pair orbit is covered.

To check uniqueness, multiply the output pair count before matching by $128\prod_b m_b!$, where $m_b$ are the multiplicities of the entries in $q$. This group order includes all translations and the sheet swap. The product equals the full ordered labelled mass, calculated separately from the orbit sizes of the source catalogue and uniformity across all orders of each directional vector. Each orbit has size at most the group order, so coverage and equality imply uniqueness and trivial stabilizers. Interchanging sheets has no fixed quota split since $85-38$ is odd. The distinguished direction of a completed facet is its unique smallest column. Hence its entire isometry class is accounted for by these symmetries at fixed $q$.

The selected joins form an independent set of the common graph. A matching of size 28 excludes 37 joins. Every surviving pair has maximum matching size 27, recomputed by augmenting paths in Python. All ten unmatched sites must be used and exactly one endpoint of each matched edge must be used. Propagate neighboring exclusions and branch on each remaining pair. Distinct join sets on a retained pair give distinct orbits, by its trivial stabilizer.

## Consequence for even squares

Write $v_i$ for the number of even-occupancy squares involving the normal $i$ of the original cut. Let $\tau$ be the distance of the full edge set to the nearest all-odd graph. If the far facet can be made all odd with $r$ toggles then $\tau\le 2r+v_i$. Keep the outer joins and the repaired far facet. The parity requirement determines the other facet edge by edge. This facet is also all odd since the four added constants and the endpoint bits cancel around each square. The changes on it cost at most $r+v_i$.

Given the prior bound $\tau\ge15$ for a hypothetical square-free 683-edge graph, **index 5 forces $v_i\ge9$**. In index 9, the 84 facets of radius two force $v_i\ge11$, and the remaining seven force $v_i\ge7$. Across the table 636 facets of radius two force $v_i\ge11$. These are necessary conditions. There is no assertion of equality in an eight-cube extension.

For each graph construct its physical 672-bit syndrome of even squares. A repair must toggle some edge of any prescribed even square. Branch on its four edges, updating the syndrome by XOR. A toggle affects only six squares. Increasing the depth from zero until success determines the minimum, and all returned repairs are separately applied to the graph and tested against every square. [The audit](reverse-audit.json) lists the frequencies by number of even squares and radius.

[Reverse84.lean](Reverse84.lean) uses [Shore81.floor](../../phase81/Shore81.lean). The hypotheses include an actual physical nearest graph, the global lower bound and existence of a fixed-shore repair of the given size. The catalogue, completeness of enumeration, recorded radii and the global distance lower bound are external to these Lean implications. Both Reverse84.two and Reverse84.three compiled in Lean 4.19.0 with axioms propext, Classical.choice and Quot.sound.

## Reproduction

Use the dependencies of [the main check](README.md) and run from this folder.

    mkdir -p /tmp/r84
    python3 -B reverse.py /tmp/r84
    python3 -B exact.py /tmp/r84
    python3 -B reverse_audit.py
    lean -j1 Reverse84.lean

The three Python commands took about 3.55 CPU seconds in total including compilation. Set LEAN_PATH to the compiled Shore81 dependency tree. The last Python command alone checks all 1,021 graphs and their minimal repairs, hashes and quota masses. The first two commands also regenerate the full census. In exact.json.gz each entry has twelve 32-bit words, six per sheet, followed by a list of separate 64-bit choices of distinguished joins. Flatten that list in order within each index to align with repairs.json.gz. Repair indices are $64a+b$, where $a$ is the local axis (6 distinguished) and $b$ is the lower endpoint with bit $a$ removed. Direction 0 has near count 38. 

## Bounded decision pilot

    python3 -B fixed.py 5 0 50000
    python3 -B fixed.py 5 38 160000
    python3 -B fixed.py 5 76 160000

The pilot used python-sat 1.9.dev25 and CaDiCaL 1.9.5. Each formula has 27,020 variables and 202,551 clauses. All three runs returned UNKNOWN, using 18.75 CPU seconds in total. Formula body hashes appear in fixed-5-*.json. These trials give no exclusion or reliable prediction of time to a decision.

There are 448 physical near edges and 128 outer join sites. Impose exact column counts, 85 outer joins, the 672 square clauses on the near facet and one clause for each selected far edge forbidding selection of its parallel near edge and both corresponding outer joins together. These constraints characterize extension exactly. Additional necessary conditions preserve the projection onto physical solutions. Every absent near edge except in direction 0 must have a selected three-edge blocker by [ordinary transfer](../../phase79/facet/README.md) or the [distinguished bound](../../phase72/). The occurrence variables only need forward implications to the three edges. Either ordinary sheet has 114 through 132 edges. The hole split at 38 is bounded as in the main check. For every 40, each of its four chambers with axis 0 has 2, 3 or 4 holes and at most 40, 42 or 44 ordinary edges respectively. These four bounds sum to 170, so at total 168 each chamber misses its bound by at most two. At least one mode must witness the correct hole count and both limits. No near isometry or reflection is imposed after fixing the far graph.
