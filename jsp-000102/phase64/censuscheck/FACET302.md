# Independent 302-edge regular-facet calculation

**Domain.** Consider a square-free seven-cube with 302 edges in the regular light-facet case. On its fourteen six-facets, take as hypotheses the bounds 132 on the two facets normal to the distinguished heavy direction, 132 on one specified side of each of three different light directions, and 128 on the nine other light facets. Each seven-cube edge belongs to six of the fourteen facets, and

    6 × 302 = 1,812 = 2 × 132 + 3 × 132 + 9 × 128.

Thus every individual upper bound is attained. In particular 132-edge facets occur on four different normals, among them three light normals. Opposite facets on an axis together count all edges except those in that direction. The directional totals are therefore 38 on the heavy direction, 42 on the three light directions with a 132 facet and 46 on the other three light directions. This supplies the required independent rooting argument. These hypotheses are part of the regular-facet application. The census does not cover arbitrary square-free 302-edge graphs in seven dimensions.

**Coverage and computation.** Use the distinguished 38 direction as the cut. Its two 132-edge layers are complete six-cube graphs. The bottom may be normalized to one of the 122 atlas representatives using only isometries preserving this axis; allow every label of the top. An independent implementation of all six-coordinate permutations and all 64 translations generates all 3,375,360 labels. For each potential dense transverse six-facet split it by the heavy direction and record the relation

    (bottom five-face, top five-face) → all 32-bit crossing sets.

Only bottom five-faces that actually occur on one of the 122 roots need dictionary entries. Inverting that dictionary makes the top labelled graph the outer loop. Compute its twelve five-face projections once, retrieve the permitted physical crossing sets, and test all root graphs whose six directional sums are a permutation of (42,42,42,46,46,46). Of the 18,887,424 such pairs, 70 have an actual dense-facet option for each required light normal. Every genuine graph passes this step. Independently choose dense-facet options on the three normals and require agreement on intersecting regions. Their union specifies 56 of the 64 transverse bits, so enumerating all assignments to the remaining eight is exhaustive. Enforce total 38, every facet size, and for each slot common to the top and bottom layers prohibit selecting both of its endpoint crossings. Output coincides on every bit with the 56 original rooted solutions. A separate diagonal scan checks all 672 squares and recomputes all 14 facet sizes for each graph. [Physical re-enumeration](facet.cpp) · [Independent physical tests and receipt](boards302.json)

An independent orbit traversal applies the five adjacent transpositions of the six light axes and translations in the first light and the heavy direction. These maps generate all cube isometries fixing the distinguished direction, of order 92,160. It recovers every one of the 20 reported orbits, verifies its exact labelled size, and assigns each of the 56 roots to the same reported class. They represent 430,080 labelled graphs with the distinguished axis fixed. [Group traversal](group302.cpp) · [Per-class rooted indices and labelled sizes](group302.json)

~~~sh
python3 -B facet.py
python3 -B group302.py
~~~

The two runs used 2.675 and 0.8911 CPU seconds, respectively, including compilation. The full board reconstruction reached 254,736 KiB. This is a native finite proof conditional on the stated facet caps, with the complete physical 132-edge Q6 atlas from the independent six-dimensional audit. No Lean theorem is used for these two enumerations. [Six-dimensional audit](README.md)
