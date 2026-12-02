# Two fixed direction columns and new seven-cube layer pairs

Let A denote a 683-edge graph of the eight-cube with direction counts consisting of one 88 and seven 85s. All physical graph files give unordered pairs of integers in [0,255]. Our search produced no square-free A graph.

## Every choice of six free directions on the 18-square template is excluded

**Any square-free graph with profile A must differ from `cap18.edges` on at least seven of the eight direction columns.** This holds after an arbitrary cube isometry of the template. Each of the 28 boards fixes both present and absent edges in its two indicated columns and leaves every one of the other 768 physical edge indicators free. There are 133 compatible choices of board and heavy direction. The exact two-direction tables exclude 90 and integer prices exclude the other 43. This is a restriction on agreement with one specified template. Other templates and the unrestricted problem remain open.

For fixed axes a,b choose two open axes i,j. Partition into the 16 disjoint four-cubes in those four directions. In each one fix its 16 bits in directions a,b. For each number of selected i-edges compute the maximum number of j-edges allowed by its 24 coordinate squares. The sum over the 16 cells is bounded by max-plus convolution. For a second, joint bound, in each cell and for nonnegative small integer coefficients c,d the table yields a valid row bounding c times the i-count plus d times the j-count. We also use the coordinate-face ceilings f(2)..f(7)=(3,9,24,56,132,304), and the eight column caps of the proposed A profile. The finite-slice upper bounds are inherited mathematical inputs, including the published seven-dimensional value 304. [Zhou, seven-cube preprint](https://arxiv.org/abs/2611.27284)

The proof files assign nonnegative integers w to these valid rows. With L=2²², let h(e)=L minus the weighted column coefficient of edge e. Add up the weighted right-hand sides, the signed h(e) for each selected fixed edge, and max(0,h(e)) for each open edge. This bounds L times the total number of selected edges. The checker verifies the strict comparison with 683L using integers. The extra prices specifically close the surviving heavy placements (2,3;5), (2,6;3), (2,6;4), with zero-based directions. On the three other templates the simple two-direction tables at the original heavy axis also close 3/28, 12/28 and 14/28 boards, respectively.

`sections.py` computes local tables by separating the first free column from the second. Independently, `verify_six.py` directly enumerates all 65,536 possible 16-bit assignments simultaneously as big-integer masks, reconstructs all row coefficients and checks both integer certificate files. The logged floating-point costs have no role in the proof. [Integer audit](six-audit.json) · [First weights](prices-six.json.gz) · [Additional weights](movable.json.gz)

## A cut in an 85-edge direction

Exactly 598 horizontal edges must remain, six horizontal directions of size 85 and one of size 88. We generated 24 labelled 298-edge layers, 24 of size 299 and 24 of size 300. The source file gives 18 seven-cube spin parents taken from the stage 61 search. A parent selects edge xy in direction d according to the parity of its lower-end bits below d, toggled by the two endpoint spins. Every square has odd parity and is square-free. We independently resampled the deleted edges in each direction four times per parent using seed 63027, retaining the directional marginals. The two layers were both free to vary.

Each layer has a unique heavy role and two groups of three distinct-from-each-other column sizes. To have the required horizontal spectrum, the heavy roles have to agree and those two groups must exchange places. In the 298+300 case a 49-edge column can pair only with the 39-edge column. In the 299+299 case a 44-edge column can pair only with another 44-edge column. The remaining 36 direction permutations are all possible bijections between the two groups. For every ordered pair and each permutation we visit all 128 translations. Counts refer to labelled placements and can include isometric copies.

| Layer sizes | Labelled placements | Exact maximum connectors | Best square-free Q8 edge count |
|---|---:|---:|---:|
| 298+300 | 2,654,208 | 76 | [674](glued-298-300.edges) |
| 299+299 | 2,654,208 | 74 | [672](glued-299-299.edges) |

The connectors must form an independent set in the bipartite intersection of the two horizontal graphs. Its maximum size is 128 minus a maximum matching. The bitset search may stop at the incumbent matching size, when that placement can no longer improve. The independent physical replay computes exact matchings for both winners using ordinary vertex-labelled augmenting paths and checks all 1,792 squares by two methods. Every sampled layer is outside the 11,115-class stage 56 library up to isometry. For this assertion we checked its sorted triples of directional edge count and unordered two facet counts, paired with its vertex degree histogram, against every old representative or generating facet. No sample signature occurs. This disjointness is specific to the cited library. [Scan and witnesses](partners.json) · [Library comparison and input hashes](outside.json)

We also cut the original one-square diagram along each of its six 85-edge directions outside the unique square's two axes. In each initial shore we enumerated every equal-size modification with at most three deletions and three additions. For fixed additions A, collect every square initially full or completed by A, and branch on deleting one of its old edges. After all squares are hit, all cardinality-padding deletions are tried. An added edge whose original three-edge blockers outnumber the whole deletion budget can be skipped because its blocking triples are disjoint. The clean shore is rigid within these bounds. Each shore containing the original square has exactly one legal repair, with three additions and three deletions. The two resulting column spectra have all counts of the same parity, on both shores. Thus every horizontal column sum is even under every relative isometry, excluding the A profile in this finite neighborhood. [Six exact cuts and their unique edge edits](cut-scan.json)

## Physical search controls

For each coordinate six-face we checked the star budget separately on both vertex shores. The per-vertex weight for internal degree d is 4 times the binomial coefficient (d choose 3), plus 2 if d=6, minus 5 if d≤2. Each shore has bound 632 according to the project’s inherited six-cube star inequality. This gives 224 tests. We also checked all proper face edge ceilings, D (even occupancy including full squares), Z (empty squares), all 128 heavy-axis closure orientations, non-unateness and full-degree vertices. [Raw physical audit](audit.json)

| Diagram | Edges | D | Z | Full squares | Failed six-face shore tests |
|---|---:|---:|---:|---:|---:|
| Original one-square A control | 683 | 7 | 0 | 1 | 1 |
| Original 11-square A control | 683 | 67 | 9 | 11 | 37 |
| Original 18-square A control | 683 | 117 | 9 | 18 | 47 |
| New tabu-walk output | 683 | 195 | 9 | 30 | 22 |
| New regrowth output | 680 | 66 | 9 | 8 | 0 |

The new 683-edge control differs in six columns from the 11-square start. It obeys every individual edge ceiling on three- through seven-dimensional faces. It improves the number of satisfied star tests at the cost of additional full squares. The 680-edge control reaches all 224 local star budgets and the reported D and Z thresholds, with direction counts (85,88,85,85,85,85,84,83). It still contains eight squares. The equal-column random/tabu walk considered all axes. The separate regrowth deleted and reinserted physical edges on all axes with a fixed final A quota, retaining zero excess on the higher-face and star budgets during addition. Two runs of 10,000 trials reached 680 and neither reached 683. These are heuristic outcomes, without an exhaustive upper bound on reconfiguration outside the certified boards. [683-edge control](steep-star.edges) · [680-edge control](growth-best.edges) · [Growth ledger](growth.json)

Fixing all 128 actual heavy-direction bits for period chart 2613 in the complete phase-62 A formula gives 6,382 variables and 36,605 clauses. A five-second Glucose 4 attempt returned UNKNOWN. Only the formula and its reproducible hash are asserted. [Bounded solve](chart2613.json)

## Replay and resources

Run `python -B replay.py` in this directory for the integer six-axis proof, physical square/shore audits and two winning intersection matchings. It uses Python’s standard library and local files. Linux or WSL with G++20 can run `python3 -B replay.py --full` to regenerate the layer samples, every relative placement, the six local neighborhoods, the growth and the three steep-search controls. With the project’s previously cited files present, `python3 -B replay.py --prior` verifies the old library disjointness and chart 2613 formula hash. The latter can be retried with `python -B chart2613.py --solve` when PySAT is installed. Time-limited solver counters can differ.

The 5.31 million placements took 0.664 CPU seconds including compilation. The library invariant scan took 0.672 CPU seconds. Price discovery used 16.80 and 4.98 CPU seconds respectively with SciPy/HiGHS. The tabu runs took 9.28 CPU seconds and growth took 4.32 CPU seconds, with peak 181,132 KiB including compilation. These costs are for the recorded runs. The fast independent proof uses no numerical solver, compiler or external graph library. [Reproduction files and measured clean replay](cold.json)
