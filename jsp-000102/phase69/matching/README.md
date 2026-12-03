# Twelve heavy holes and the four–eight split

Suppose a square-free eight-cube has 88 edges along one heavy axis and 85 along each other axis. Cut along a light axis. On the near side suppose 52 of the 64 heavy edges occur and the other six directions contribute 246 edges. If a least of those six directions contributes 38, cutting along that direction **cannot divide the twelve heavy holes into four and eight**. The five–seven and six–six splits remain open here. This theorem allows every arrangement of the other seven-dimensional shore, all 36 of its heavy edges and all 85 crossings of the first cut. The full 683-edge problem remains open.

### The near side

The other five columns total 208. Along the least ordinary axis split the 12 holes as k and 12−k with k≤6. The two pieces are prisms over five-cubes. For k≤3 their horizontal sum is at most (80+5k)+(112−k)≤204. For k=4,5,6 the respective maxima are 100+108, 101+107 and 104+104. These scalar bounds come from phase68/next12/README.md, including its cited six-cube census. They imply a universal minimum column of 38 in the 246 branch. The far side must contribute 264 ordinary edges, hence comprises two 132-edge six-cubes. By the stage-64 atlas their compatible directions give 24 possible unordered near spectra with minimum 38 and maximum at most 44. Projection onto parallel faces of ranks 1 through 4 eliminates 14 spectra, also excluded by the four-column bound 168. The other 10 have 231,350 projected assignment records. The preliminary catalogue covers all three splits.

For k=4, each of the 20 slots incident to a hole in the small prism occurs in both horizontal layers. Each of the remaining 60 slots occurs once. The 120 labelled hole words allowing 100 have one orbit, and the 11,104 labelled optimal colourings have 209 orbits under its stabilizer and exchange of the heavy layers. The stage-68 isolated-prism catalogue supplies those 209 representatives. All five horizontal counts are 20. The other prism has 108 ordinary plus 24 heavy edges. It belongs to the complete 132-edge six-cube catalogue. All six choices for its heavy direction, coordinate orders, translations and swap of its heavy layers are allowed. The 122 atlas representatives yield only three possible near spectra, so this near classification holds without assuming existence of an opposite shore. For each surviving ordered mask and quota, prisms.cpp materializes every 132-edge graph in that placement and deduplicates the entire physical graph.

To add 38 edges splitting these two prisms, their common graph on 64 sites must have a vertex cover of size at most 26. The following counts fix a representative of the four-hole prism and allow all developed placements of the upper prism. The five-column vectors omit the common 38-column.

| Other ordinary columns | Upper placements after the projection | Pairs tested against the 209 lower charts | Pairs with matching size ≤26 | Resulting physical near graphs |
|---|---:|---:|---:|---:|
| 40,40,40,44,44 | 8,896 | 1,859,264 | 0 | 0 |
| 40,40,42,42,44 | 33,248 | 6,948,832 | 2,457 | 2,510 |
| 40,42,42,42,42 | 12,672 | 2,648,448 | 1,138 | 1,138 |

For every feasible pair the matching size is exactly 26. Each of the 12 unmatched sites is selected. Each matched edge supplies exactly one selected site. A selected site forbids all its neighbors, and excluding a matched site forces its mate. Branching on both orientations of every undecided pair gives 3,542 unique completions and 53 pairs with two completions. nears.json.gz stores all 3,648 labelled near graphs with normalized lower prism. Isometric graphs can occur in different charts. The physical read-back constructs 298 edges from each record, checks all 672 squares of each graph and produces 3,648 distinct edge sets. All have zero empty squares. Exactly 3,232 have odd occupancy on every square. The other 416 have 10, 16, 20, 32 or 36 two-edge squares. near298.edges gives one physical equality example and audit.json identifies a particular square that becomes forbidden when completed.

### Crossing to any far shore

Write the near side in the heavy direction as sheets A and B with heavy hole set H. Let F,G be two placed 132-edge far sheets. The six direction sums of A,B,F,G must all equal 85. Along the outer direction let X,Y be the sets of selected sites in the two sheets; write Z for the 36 far heavy-edge sites. All joins are encoded exactly by

    X independent in A∩F,  Y independent in B∩G,  Z independent in F∩G
    |X|+|Y| = 85,    |Z| = 36,    X∩Y∩Z ⊆ H.

The last condition accounts for the square in the two splitting directions. Surplus sites can be discarded. For each normalized near graph the stage-68 far.cpp finds the least attainable matching in each direction stratum independently on both layers. Its inputs contain every orbit point of the atlas. joint.cpp retains all labelled layers capable of a combined matching size at most 43. It deduplicates complete layer masks before pairing. It requires a matching of size at most 28 in F∩G. If the first two maxima add to exactly 85, it forbids using a far heavy edge at sites mandatory in both crossing sets and outside H.

The eight disjoint shards contain all 3,648 near graphs. No shard reached the Cartesian-product cutoff. Of 5,659,953 pairs entering the Cartesian step, 1,328,530 meet the combined matching test, 171,827 also meet the far-edge matching test and 13,176 reach the final test. An edge either contributes an endpoint to the far cover or forces all its neighbors into that cover. For each resulting 28-site cover, covers.cpp computes a matching in the complete seven-dimensional crossing graph. A matching of 44 disjoint edges prevents 85 crossings. This first pass tests 1,893,287 physical 36-site choices, with a per-pair cap of 10,000. It leaves 117 far pairs on 64 near graphs.

Two independent terminal searches cover all 117. three.cpp forms maximum independent sets in the three reduced graphs. If they meet the required sizes but have a common forbidden site, every solution bans this site in at least one of the three graphs. All three choices are tried and 91,770 nodes finish the search. tailcheck.py independently returns to far covers, adding the matching obstruction from the already forced far heavy sites at each partial assignment. It finishes with no leaf limit reached, after 82,949 branch nodes and 1,299,935 explicit complete far choices. A positive control with empty horizontal layers realizes 92 cross sites. Both routes start from the same physical frontier. The atlas and earlier prism/face capacities are native upstream theorems. This directory contributes native computations and physical checks.

### Replay and measurements

From this directory with Linux or WSL, Python 3, g++ supporting C++20 and a BMI2-capable CPU, run

    python3 -B replay.py
    python3 -B replay.py --full

The first command verifies every near edge graph and square, independently disposes of the 117 terminal far pairs and reconciles all receipt IDs. The full command also regenerates the projection, the prism tables, all eight matching shards, and the original tail. The consumed upstream inputs are phase63/transfer/caps.txt, phase64/census/atlas132.json.gz, phase67/construction/matching.hpp, phase68/joint/boards.cpp, phase68/next12/slices.py, phase68/cuts/isolated/universal.json, and the far.cpp, joint.cpp and covers.cpp sources in phase68/construction. Derivations and independent upstream reconstructions are described in phase64/censuscheck and phase68/next12. The stage-64 atlas SHA256 is 3ec1060687e9bd307aa57e90a2643e0d8273c3da1b1a38e0f83514532d17be2c.

The first eight complete shards used 156.269 single-core CPU seconds including compiler subprocesses. The physical tail used another 11.861 seconds. Its independent terminal replay took 0.716 seconds. Projection, prism comparison, full near enumeration and edge-list audit respectively took 2.818, 1.350, 1.746 and 1.556 CPU seconds. Largest child RSS in the eight main shards was 155,484 KiB. Lower-scale pilots are recorded separately. During final testing an initial runner named queue.py shadowed Python's standard module and inadvertently repeated two completed shards (20.796 and 20.913 CPU seconds) and part of a third before termination. The archive uses run_shards.py. Timings of the terminated fragment were not recorded. These repeats do not enlarge the mathematical coverage.

### Lean interface and archive boundary

With stock Lean 4.19.0, run `lean Join69.lean`. The theorem `Join69.squareFree_iff_three` states the three-independent-set equivalence above for the real six-bit address flip, the two additional bits, and each physical coordinate-square category. Its two hypotheses are that ordinary squares in the four sheets and heavy-axis squares in the near shore are already square-free. Every physical edge graph supplies these predicates by edge membership. The single-module kernel check printed only `propext` and used 0.635 wall seconds. The 209-colouring table, 132-edge atlas, Q4 capacities, finite matching and cover searches, and 3,648-way coverage were verified by native programs. A Lean theorem joining these computations to the headline exclusion remains open.

release.txt lists the required files in this directory. The parent archive must also provide the external phase inputs listed under Replay. manifest.sha256 hashes every file on the local release list, including release.txt. The quick native replay plus the separate Lean command are sufficient for the stored endpoint checks. Full enumeration requires `--full`.

