# At least three heavy holes in each two-light-coordinate cell

**Computational proposition.** Suppose a square-free subgraph of the eight-cube has profile A, with 88 edges in the heavy direction and 85 in each of seven light directions. Fix any two light directions and values for those two bits. At least three of the 32 potential heavy edges in the resulting six-cube must be absent. Thus the proposition applies to all 84 choices of a cell. It has no restriction on the occupancies of nonfull squares.

## Reduction to a saturated prism

Fix the two light directions. Write the four cells as a square of prisms. Each prism consists of two five-cubes, one for each value of the heavy coordinate, with heavy edges between corresponding sites. The five remaining ordinary directions contribute 425 edges over the four prisms. Each prism has at most 112 such edges by the five-cube bound 56. At a slot along an ordinary direction, selection of both horizontal copies requires a heavy hole at an endpoint. Thus with k holes a prism has at most 16+k ordinary edges in each direction. For k≤1, the total is at most 85+3·112=421.

Suppose there are two holes in the low prism. It must contain 89 or 90 horizontal edges. If it has 89, the other six sheets all have 56. Their column counts are even by the complete five-cube catalogue. To get the five odd counts of 85, the low counts would each have to be odd and at most 18, hence at most 17. This contradicts 89.

So the low prism has 90 and the other three have 112, 112, 111. The low counts all equal 18. All ten horizontal slots meeting a hole are doubled, and the other slots have exactly one copy. Indeed, the bound 90 equals 80 slots plus ten hole incidences, so adjacent holes would give strictly fewer extra copies. Holes at distance two would double all four edges of a square in both layers. The two closed hole neighborhoods are consequently disjoint. Five high sheets have 56 edges, and the exceptional sheet has 55 with all five column counts odd.

## A local cost on each adjacent prism

Take either high prism adjacent to the low one. On the 32 sites write Y for the set of its heavy edges and X and Z for the two sets of light crossings from the low prism to this prism, in the two heavy layers. Put h=|Y| and p=|X|+|Z|. At site u charge

    d(u) = 2 - [u in Y] - [u in X] - [u in Z].

This charge is nonnegative outside the two low holes, since selecting the three flags and the low heavy edge fills a square. Inside either hole it is at least −1.

Consider a low hole u incident to an edge uv of the common graph of the two adjacent high sheets. The high heavy edges cannot occur at both u and v. In each heavy layer the low edge uv is present by saturation, and the high edge uv occurs by definition of common graph. Thus each crossing flag is also forbidden from occurring twice on u,v. Hence d(u)+d(v)≥1. Different holes use disjoint neighborhoods. If both holes have a common-graph neighbor, then the sum of the charges is at least 2, giving h+p≤62. If only one hole has such a neighbor the total is at least 0, giving h+p≤64.

Every 56-edge five-cube has minimum degree at least three, as checked on the complete catalogue. If an adjacent prism consists of two 56-edge sheets, their common graph has minimum degree at least 3+3−5=1. The bound h+p≤62 always applies to this prism.

## Position of the exceptional sheet

On the opposite parallel edge of the square of prisms, each heavy layer joins two high five-cubes. The six-cube bound 132 gives at most 20 crossings between two 56-edge sheets and at most 21 between a 55- and a 56-edge sheet. Therefore p≥44 always, and p≥45 if the exceptional sheet belongs to the adjacent prism under consideration. Every adjacent 56+56 prism has at most 18 heavy edges. The diagonal prism itself has at most 20 or 21 heavy edges according to whether it contains the exceptional sheet.

If the exceptional sheet is diagonal, the total heavy count is at most 30+18+18+21=87. If it is adjacent, that prism must contribute at least 88−30−18−20=20 heavy edges. Since p≥45, its h+p is at least 65. Hence **both** low holes are isolated in the common graph of its 55- and 56-edge sheets. The 56-edge sheet has degree at least three at every site, so the 55-edge sheet has degree at most two at both holes.

## A small finite obstruction

The complete five-cube catalogue has 78 representatives with 55 edges and all column counts odd. Their minimum degrees are at least two. Respectively 32, 34 and 12 of these representatives have zero, one and two degree-two sites. Only four have two such sites at distance at least three. Normalize the 55-edge sheet and let the 56-edge sheet run through all 10,160 labelled graphs, with simultaneous translation and permutation of the holes. Requiring that both specified sites are isolated in the common graph gives the following exhaustive list.

| 55-edge graph, hexadecimal | Two holes | 56-edge graphs remaining | Least common matching |
|---|---|---:|---:|
| 16bdbde97ef7e76ebd6b | 8,15 | 14 | 14 |
| 17aebdfb7ee5e779bd6b | 4,15 | 14 | 14 |
| 3ddb9ee7e6db79e7977e | 22,29 | 84 | 13 |
| 6bbd7e97977e9ee7db6d | 15,26 | 84 | 13 |

The heavy sites form an independent set of the common graph. Thirteen disjoint common edges force at least thirteen of the 32 sites to be absent, leaving at most 19 heavy edges. This contradicts the necessary 20. The same calculation covers both positions of the exceptional neighbor and either choice of its heavy layer.

## Proof records and replay

From this directory, with Python 3 on Linux or WSL and stock Lean 4.19.0, use

    python3 -B check.py
    python3 -B witness.py
    python3 -B generate.py
    python3 -B cold.py --lean lean

The first enumeration uses isometry generators and augmenting paths. The independent second enumeration applies all 120 orders and all 32 translations directly to endpoint pairs, builds a breadth-first augmenting-path matching and emits thirteen distinct common edges for every one of the 196 sheet pairs. Read-only replay checks all 26 endpoints for distinctness and both sheets for membership and compares the complete certificate array. The two discovery runs used 0.106 and 0.2358 CPU seconds. They use only Python's standard library. The uncompressed proof array SHA256 is ade08ded537f0651ac9ed14db7044922a7fbf096a51a6b41ea02f66e0c85a3ba.

The input is [the 55- and 56-edge five-cube catalogue](../../phase63/nextfaces/high-five.json), SHA256 def1d2f039be2c4856d1c76175e4583e60a48e7311364971ddd0a87958250a78. Its exhaustive enumeration and independent check were performed in phase19/catalogue. The first enumeration also imports images from phase68/cuts/isolated/scan.py. Edge bit 16i+r denotes direction i with lower endpoint formed by inserting a zero at bit i of the four-bit number r. The numerical extremal bounds for five and six dimensions are upstream inputs. The stage-64 six-cube catalogue is unnecessary for the 196-pair obstruction.

Thin69 imports only Std. In `Thin69.matching13`, thirteen explicit endpoint pairs and six remaining sites, whose concatenation permutes the 32 sites, imply a bound of 19 on any selection independent on those pairs. `Thin69.site_charge`, `Thin69.double_charge`, `Thin69.diagonal_impossible`, `Thin69.adjacent_requires_twenty` and `Thin69.any_hit_impossible` supply the integer charge and final placement arithmetic. The module was checked in Lean 4.19.0 with only standard axioms. The physical argument above supplies the local inequalities. The supplementary module ThinData69 imports Thin69 and embeds exactly 196 concrete pairs of 80-bit graphs. The Python generator checks the original compressed record digest and the two sheet sizes, then uses the fixed slot numbering to translate each matched endpoint pair to a slot index. The six other sites are explicit. The generator compares the embedded records against the archived endpoints in read-only mode.

`ThinData69.slot_geometry` checks the cube endpoints for every possible slot. `ThinData69.entry_count` and `ThinData69.all_ready` use kernel reduction to check the table length, simultaneous membership of all thirteen edges in both actual graphs, and a sorted permutation of the 32 positions consisting of all endpoints and the six residual sites. `ThinData69.all_terminals` states that for every row belonging to the embedded table and every Boolean selection independent in its two-mask common graph, the number of selected sites amongst positions 0 to 31 is at most 19. The finite matching check has no axioms, and the terminal theorem uses only propext and Quot.sound. The graph-to-cell argument, coverage under isometries, sheet cardinalities and minimum degrees, and the original catalogue's completeness remain separate native or mathematical inputs. The complete 84-cell statement is a computational proposition.

The clean runner copies only the two Lean sources to a fresh temporary directory and compiles both there. Use `--lean /path/to/lean` if Lean is outside the executable path. No imports from other project directories are needed for either Lean theorem.
