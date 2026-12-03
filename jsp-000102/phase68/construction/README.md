# Seven-dimensional constructions from heavy-axis holes

The labelled graph in **h11-297.edges** realizes 297 edges in Q7 with 53 in a specified direction. The other six contain 39, 41, 39, 43, 41, 41. All 672 squares contain either one edge (117 squares) or three (555 squares). h11.py independently reads the unordered physical edges and checks uniqueness, adjacency, directions and every square. The matching upper bound for this seven-dimensional problem is a separate result of phase68/eleven.

In Q8 the profile A has one heavy axis of weight 88 and seven light axes of weight 85. We cut along one light axis. The following finite exclusion is about **any far shore**.

> Suppose the near Q7 shore has odd occupancy on every coordinate square and its heavy-axis missing edges form, up to a Q6 isometry, the set H = {12,21,23,26,27,31,33,34,35,38,41,48}. No square-free Q8 with profile A has that near shore.

The far shore, the 85 crossing sites and the coordinate choices on the far shore are unrestricted in this statement. Other twelve-hole sets, and near shores with even face occupancies, are outside its scope. There is no new 683-edge C4-free graph.

## From one hole set to all near shores

Write the two heavy layers as Q6 sheets. On a lower-sheet edge x–y in direction i set the reference sign to (−1) to the power equal to the number of 1-bits of x strictly below i. The reference has negative sign product on each square. Any other sign pattern with that product equals the reference multiplied on x–y by σ(x)σ(y). Indeed, the quotient of the signs has product +1 on square boundaries, so multiplication along a path is independent of path. Repeated coordinate flips can be cancelled after transposing adjacent different flips across a square. Retain positive edges in the lower sheet. An odd vertical square forces its upper edge to agree with its lower edge precisely when one endpoint belongs to H. Consequently the total horizontal count is 192 plus the sum of the signed lower-edge terms on the edge boundary of H.

Fix the signs on H up to simultaneous negation. If a vertex y outside H sees signed sum t(y) from its neighbors in H, its best contribution is |t(y)|, and its sign is free only for t(y)=0. orbit.py enumerates the 2,048 normalized assignments on H; the gain-frequency pairs are (42,48), (44,256), (46,560), (48,640), (50,400), (52,128), (54,16). The two far Q6 sheets together hold at most 264 edges by ex(Q6,C4)=132. The six ordinary horizontal directions require 510, so the gain must equal 54. The independent choices at the zero fields give exactly **512** distinct physical near words; each contains 298 edges, including 52 heavy edges. The stabilizer of H under coordinate permutations and translations in Q6 has order two. Together with swapping the two heavy sheets it gives **128** groups of four physical graphs. No near graph is dropped by taking one representative per group.

The direction maximum on all these 298-edge near graphs is 52. For comparison the 14,247 labelled input entries of phase67/construction/search.py have largest column at most 48 at 298 edges. In its separate 1,648-entry output bank that maximum is 44. This degree invariant proves inequivalence to these two named comparison sets. gallery.json locks both byte sequences; the comparison does not purport to classify other researchers' possible graphs.

## Every eligible far shore and every crossing set

Each far Q6 is now extremal, with 132 edges, and the far heavy column must contain 36 edges. We use the earlier complete 122-orbit enumeration in phase64/census/atlas132.json.gz, SHA256 3ec1060687e9bd307aa57e90a2643e0d8273c3da1b1a38e0f83514532d17be2c. Its completeness is an inherited input, independently treated in phase64/censuscheck. far.cpp places every representative under all 720 permutations and 64 translations, 5,621,760 placements before duplicate removal.

Let Ni and Fi denote near and far six-dimensional sheets at heavy bit i. Let Zi be the allowed outer crossing sites in this slice and Y be the far heavy crossing sites. Then Zi is independent in Ni∩Fi, Y in F0∩F1. The only remaining square condition involving both heavy and cut axes is Z0∩Z1∩Y contained in H. These conditions are also sufficient once the four horizontal sheets themselves are square-free. For the target, |Z0|+|Z1|≥85 and |Y|≥36 suffice by deletion.

The maximum size of an independent set in a bipartite graph on 64 vertices is 64 minus its maximum matching. Price each far sheet independently (346,423,296 single-sheet pricing calls), retaining its six ordered column counts. Match spectra with componentwise sum equal to 85 minus the near counts. Of 315,664 resulting sheet pairs after the single-sheet cutoffs, 46,679 pass the combined matching bound of 43; 11,209 also permit 36 far heavy edges. When the sum of the first two matchings equals 43, both outer independent sets must be maximum. To certify that v belongs to every maximum set, the code checks that deleting v still permits a matching of the original size. Sites outside H forced in both sets are forbidden in Y. All charts were processed below the program's size limit. Exactly 1,201 sheet pairs then remained.

For each remaining triple of graphs, take independent maxima after any already forbidden sites are removed. If the required totals fail, close the branch. Otherwise, if a collision v outside H belongs to all three choices, every solution must omit v in at least one set. Branch on those three alternatives. This exact recursion closes all 1,201 rows in 119,404 nodes.

The separate covers.cpp terminal instead enumerates every far 28-site vertex cover, equivalently every allowed exact 36-element Y. It uses include/exclude branching with a matching lower bound; when no graph edge remains any combination of remaining free cover vertices is admitted. For every resulting full far graph it recomputes the maximum matching against the near graph by an independent augmenting-path implementation, with early stopping only when the current incumbent can no longer improve. There are 139,797 far choices and 108,509 branching nodes. This terminal uses the first computation's 1,201 input sheet pairs but imports none of its matching code. Its exact minimum matching on **those pairs** is 55; this quantity is not asserted for pairs earlier discarded using the target-683 bound.

The clean witness new-clean.edges has 671 edges and square histogram (1,324,28,1439,0). With the same horizontal shores, new-A.edges attains the 683-edge A count and has 28 squares with four edges. They are useful positive and negative controls. The overall clean construction benchmark from earlier phases remains stronger.

## A deletion obstruction applicable to every hole set

Suppose the two Q7 shores of a target A graph are obtained solely by deleting edges of two square-free parent shores. Assume only that each parent's squares containing the heavy axis have odd occupancy. Let h denote the final near heavy-hole count. If the total number of heavy edges deleted from the parents is even, then h≤13 is impossible. For h=14, both parent far Q6 sheets must be extremal and each of the six ordinary directions loses exactly one edge in the two shores combined.

For a parent with h' holes, fix an ordinary direction. Its 32 vertical squares partition all parent edges of this direction and count each of its 64−h' heavy edges exactly once. Hence its column count is congruent to h' modulo 2. The final two shores have 40 heavy-axis holes in total; under the assumed even deletion count the parents also have an even sum of holes. Every combined ordinary parent column is even and at least 85, hence at least 86. The two parents therefore have at least 516 horizontal edges altogether. If h≤13, the parent near hole count is at most 13. Layer67.facetPrice (phase67/facets/Layer67.lean) gives 7E≤13h'+1592; this physically stated inequality uses the cited Q6 one-shore cost hypothesis. Thus the near parent contributes at most 251 and the far at most 264, a contradiction. At h=14 the same argument forces exactly 14 original near holes. Its six ordinary columns are all even; the upper bound from the tariff is 253, hence in this case at most 252. This forces equality in 252+264=516 and gives the claimed six losses. Parents with an odd total of heavy deletions are not covered.

## Replay and costs

From this directory, the default physical checks use only Python 3 and the local files.

    python -B replay.py

The following additionally replays the exploratory portfolio, full restricted matching proof and independent vertex-cover terminal. It requires Linux/WSL, Python 3, g++ with C++20 and the project-relative phase64/census/atlas132.json.gz plus phase67/construction/{matching.hpp,verify.py}.

    python3 -B replay.py --full

The gallery comparison can be added with --gallery; it requires phase67/construction/search.py, its locked historical source inputs, and phase67/construction/nested-banks.gz. h11.py --find regenerates the Q7 witness with the deterministic sparse-spin search and checks the exact bytes. Each physical edge table contains decimal low and high vertex numbers, separated by one space.

| Recorded run | CPU seconds | Wall seconds | Scope |
|---|---:|---:|---|
| run.py | 3.384 | 5.377 | Search and price 14 selected cases; peak child 144,932 KiB |
| joint.py | 1.355 | 2.388 | Nine untrimmed near-shore pilots |
| orbit.py | 11.358 | 13.002 | All 512 eligible near words and all compatible far sheets |
| controls.py | 0.630 | 1.684 | Independent exact 1,201-row terminal |

The search samples use 400 restarts of 4,000 proposals for each of four hole counts. In the twelve-hole sample there were 294 distinct saved words at gain 54 and seven at gain 56. In the initial five trimmed (gain-56) pilot cases allowing two ordinary deletions raised unresolved possibilities; their certified outer-matching lower bounds ranged from 35 to 41. That pilot does not exclude these sources. Work here is local and finite; no unrestricted Q8 upper bound follows.

