# One interacting pair on each seven-dimensional side

**Restricted maximum 682.** Take any two, possibly repeated, of the 48 original seven-faces specified in [walk](../walk/README.md). In each face independently choose a set of vertices containing at most one unordered pair at Hamming distance one or two. Replace the edge indicators incident to the chosen vertices arbitrarily. Place the two faces by any relative coordinate permutation and translation, and choose any subset of the 128 joining edges. A square-free graph in this family has at most 682 edges. The three inputs attain this bound. Both sides may have an interacting pair. There is no limit on the number of additional centres apart from the separation constraint, and no restriction on the edge profile or oddness of squares.

Equivalently, take any square-free graph with at least 683 edges and cut it in any direction. At least one of its two seven-faces has the following property. For *every* isometric placement of *every* one of the 48 source faces, *every* vertex cover of the horizontal symmetric difference contains at least two distinct close pairs. Here a close pair has distance at most two, and two pairs can share a vertex. Indeed, if each side had an admissible cover relative to some source then the graph would belong to the excluded family.

## Dominance of local edits

Each connected block of centres at distance one or two is a singleton or the unique pair. No coordinate square meets two blocks. Fixing all edges outside a block at their original values therefore decides horizontal legality independently of all other edits. A singleton requires only the maximum-cardinality star choices and the option of leaving it unchanged, by the dominance argument in walk.

For a two-centre block, let m be the greatest feasible cardinality of the edges incident to the two centres together. Count the edge joining adjacent centres just once. An assignment with cardinality at most m−2 is dominated by a maximizing assignment, since deleting the two joining sites at the centres pays for every new conflict with the opposite face. Keep every maximizer and all remaining assignments of size m−1 except when a maximizer introduces new edges all incident to one vertex. That vertex alone then suffices to pay for any new conflict. This test concerns only *newly selected* edges. Deleted horizontal edges create no conflicts. A change confined to the star of just one centre is covered by the singleton case. Any necessary promotions to maxima in that case preserve horizontal legality because the other blocks are separated. Each nontrivial dominance step strictly increases the horizontal total. This proves that the restricted enumeration suffices for an upper bound on the complete family.

The geometric dominance and patching argument specializes the abstract lemmas Star74.dominates and Star74.patch. For a block replaced by a higher-cardinality choice let cs contain the one or two sites just described. The new common graph outside cs is a subgraph of the previous one, and the horizontal gain is at least the length of cs. The previous set of joining sites is independent in the old common graph. These are the hypotheses of Star74.dominates. The physical specialization and the numerical census remain outside Lean.

## Computation

For one original face and one variant let e be the horizontal count and s the number of changed centres. Give the original face the largest value of e+s in its variant list. The common graph of an original pair having a matching of size k bounds the edited eight-dimensional count by 128−k plus both such values. Indeed, omit all changed centres from the new joining set to make it independent in the original common graph. This is the argument of Star74.baseBound. Any placement unclear at this stage is checked against the actual modified faces.

The first implementation separates the ordinary two-leg conflicts of a star from the squares meeting both centres. Adjacent centres agree on their shared edge. Selecting this edge together with two parallel lateral legs is forbidden when the fourth old edge is present. At distance two, selecting all four legs in the differing directions is forbidden. The census found 48 singleton, 4,569 adjacent-pair and 4,066 distance-two-pair edit records across the 48 original faces. Combining disjoint blocks gives 14,200 variants, including unchanged faces and possible duplicate words. The maximum e+s credit above the original count was four on any face.

Both scans test 758,661,120 placements of the unordered original pairs with repetitions. Exchanging the sides inverts the relative isometry, so testing one order suffices. Both scans leave 45 placements needing edited comparisons. The primary implementation tests 2,755,000 more pairs after per-variant bounds. The second tests **all 3,444,318** variant pairs in those placements. It obtains the needed disjoint matches greedily in all but six cases, for which it verifies explicit breadth-first matchings. Both give the upper bound.

The second implementation forms all 448 physical edges and 672 squares. For each block it tabulates every subset of its mutable edges (7, 13 or 14 positions), marking forbidden assignments by upward closure of any square whose remaining fixed edges are present. It checks the entire surviving local option list against the first implementation, combines the options independently, and tests every resulting face for all squares. Its placement scan uses different edge labelling, Gray-code translations and different greedy orders. Both native scans share the input faces and the mathematical reductions above. Neither is a kernel-checked proof of the physical enumeration.

## Replay

Include the files in ../walk/release.txt and this directory's release.txt. Run here on Linux or WSL with Python 3.11+ and g++ supporting C++20.

    python3 -B test.py
    python3 -B independent.py

The measured local costs including compilation were 11.65 and 16.48 CPU seconds, with 324,180 and 334,696 KiB peak child RSS. These totals exclude an initial unsuccessful pilot attempting multiple interacting pairs, which hit its 200,000-variant guard on the third original face. Multiple interacting pairs on one side, larger connected blocks, and arbitrary other input facets remain outside the statement.
