# Flat seven-faces and the proportion of eligible six-faces

A six-face is eligible if it is isometric to a six-facet of one of the ten specified high seven-types. In a clean seven-cube **thirteen eligible facets already imply that the whole seven-face is high**. For dimension eight this gives the following stronger bounds on the 112 six-faces.

| Eight-cube | Minimum number of ineligible six-faces | Maximum number eligible |
|---|---:|---:|
| Any clean graph | 44 | 68 |
| Clean graph with no high seven-face | 48 | 64 |

These bounds also apply to every eight-face of every clean graph on a larger cube. Averaging over eight-faces gives an eligible proportion at most 68/112 in every dimension at least eight. Neither bound on 112 is claimed sharp.

## The flat classification

Use a fixed eligible six-face as the bottom of a seven-cube. An isometry sends it to one of the 116 labelled representatives in the input trace table. They may include equivalent representatives; this only duplicates cases. Each of the twelve adjacent six-faces contains a known bottom five-face. The stage-53 physical catalogue gives all its possible eligible extensions, with the entire adjacent column of 32 vertical edges and its entire upper five-face. Thus agreement of these assignments on shared physical edges is necessary. All twelve lateral faces together determine the whole graph: every vertical edge is seen six times and every upper edge five times.

The joins over the 116 anchors gave 355 distinct (bottom, completion) pairs. For each bottom the resulting set was exactly the set prescribed by the previous high-seven extension table. In particular the opposite six-face is automatically eligible. If a seven-cube has one allegedly ineligible facet, choose that facet as the top. The opposite and the twelve sides are eligible, so the preceding classification forces the top to be eligible as well. Conversely each high graph has fourteen eligible facets by definition.

Any eight-cube with all six-faces eligible would now have all sixteen seven-faces high. Direct joining over each of the ten bottom seven-types gave zero completions with every lateral seven-face high; this also follows from the stage-54 opposite theorem. [All joins](flat.json)

A second program computes its own coordinate indices and uses four determining sides. The two facets with each of two distinct normals jointly cover every unknown upper and vertical edge. It intersects the corresponding two complete partitions of the vertical bits and then checks each remaining side separately. Its 116 seven-dimensional solution sets and all ten empty eight-dimensional ones match the full result. Both searches use the phase-53 input catalogue independently audited at the time. [Second calculation](alternative.py) · [Second receipt](alternative.json) · [Input and prior independent audit](../../phase53/price-audit/README.md)

## Seven-faces with few ineligible facets

Write d for the true number of ineligible six-facets. To cover every seven-face with 2–5 defects, choose an eligible bottom and allow four of the twelve lateral facets to be arbitrary. For d≤4 any eligible root suffices. For d=5, some opposite pair contains exactly one ineligible facet, because five is odd. Put the ineligible member of this pair at the top. At most four sides are then ineligible. The eight prescribed sides still cover every upper and vertical edge, since at most four of the five occurrences of an upper edge can be removed. Enumerate every set of four omitted sides. Recount all twelve side conditions for each completed word and test the opposite directly under all six-dimensional axis permutations and translations that preserve local signatures. A square can be contained in the unchecked top and all four omitted lateral facets. The program therefore tests all 672 physical squares on every individual candidate before the isometry reduction.

The counts of distinct labelled (root, completion) pairs with d=2,3,4,5 were 18,22,151,541 after the square check. Of 631 five-defect candidates, 90 contain a square. Identifying two completions only after an explicit seven-cube isometry maps their entire edge words to each other gives 1,1,7,29 representatives. These are rooted enumeration counts and then unrooted orbit counts. [Shell enumeration](shells.py) · [Isometry checks](orbits.py) · [All representatives](gap.json)

## The 112-face inequality

For a vertical extension of a seven-face with d ineligible facets, each of the 84 transverse six-faces restricts the 128 vertical bits on a specified five-face. Generate the full labelled trace domains, including upper-face labels absent from the canonical seed rows, with all five-dimensional coordinate permutations and translations. An upper bound on the simultaneously eligible transverse count is the maximum number of assignments to distinct cells agreeing on their shared bits. The graph with these assignments as vertices and agreement as edges encodes this number as a maximum clique. The solver prunes with a coloring upper bound. Allowing arbitrary upper horizontal edges gives the first relaxation. For the six weakest representatives we also require agreement of all prescribed upper edges and solve the smaller clique problem. It is safe to ignore any additional forbidden squares in these upper bounds. [Vertical bounds](gap.py) · [Upper-edge refinement](mixed.py)

Choose a seven-facet with the smallest d among all sixteen, so its opposite contributes at least d further defects. If the transverse upper bound is U, there are at least 2d+84−U ineligible six-faces in the eight-cube.

| Minimum d | Number of seven-types | Maximum transverse count using only verticals | Lower bound after refining weak rows |
|---:|---:|---:|---:|
|0|10|45|44 using the earlier exact bound U≤40|
|1|0| |impossible|
|2|1|44|51|
|3|1|47|48|
|4|7|47|50|
|5|29|51|48|
|≥6| | |48 by counting facets|

For the last line each ineligible six-face occurs on precisely two of the sixteen seven-facets, giving at least 16·6/2 = 48. The d=0 bound uses the earlier joint physical maxima of the ten types. [Earlier exact bounds](../../phase53/price/joint.json) · [Final six refinements](mixed.json)

## Reproduction

From this directory under Linux or WSL run the following checks. The last two need a C++20 compiler. All four default commands compare against their stored receipts.

~~~sh
python3 -B flat.py
python3 -B alternative.py
python3 -B gap.py
python3 -B mixed.py
~~~

The recorded runs used 0.162, 0.229, 4.088 and 1.682 CPU seconds respectively. Their maximum resident sizes were 15,752, 14,548, 128,724 and 121,420 KiB. The six-face integers obtained from the seven-dimensional source and their isometry completeness are inherited from the prior project data. The isometry program and clique routine used by the last two checks are in stage 53; stage 54 supplies fixed-dimension geometry helpers. None of these local statements requires a global square-free Q8 enumeration.
