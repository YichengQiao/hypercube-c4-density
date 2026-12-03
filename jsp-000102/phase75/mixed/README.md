# Two independently edited square stars in the eight-cube

**Restricted maximum 682.** Make a library from all coordinate seven-faces of the following four 682-edge inputs.

* [A682](../../phase74/walk/A682.edges) from the preceding walk
* [nonodd](../../phase74/walk/nonodd.edges)
* [pool-299-0](../../phase56/layers-a/pool-299-0.edges)
* [source-legal](../../phase62/layers/source-legal.edges)

Take any two faces from the library, allowing repetition. On each side independently choose any one coordinate square. Change the presence of any of the 24 edges incident to its four vertices. Apply an arbitrary relative isometry to the two sides. Choose any subset of the 128 joining edges. If the resulting graph is square-free, it has at most 682 edges, and this bound is attained. Neither the direction totals nor even-square counts are prescribed.

The four inputs have 64 face occurrences and 50 distinct labelled face graphs. The primary run also included [D682](../../phase74/walk/D682.edges), identical to A682. The second run removes all duplicate input words. The [previous close-pair search](../../phase74/adjacent/README.md) permits many separated edits and at most one close pair per side. Here all six pairs of centres in a square are close, and edits at all four vertices can interact. Neither family of support sets contains the other.

## A physical optimizer

The list [n5.edges](n5.edges) has 298 horizontal edges on side zero, 299 on side one and 85 joining edges. Place two original faces in the same frame by dropping bit 0. Side zero uses nonodd at bit 0 equal to zero, side one uses source-legal at bit 0 equal to one. The new joining axis is bit 7. Each side changes 17 edges. The supporting centre sets are respectively $\{113,117,121,125\}$ and $\{101,103,117,119\}$ in the seven-bit coordinates. Branching on one endpoint of each uncovered changed edge verifies that **neither edit has a vertex cover with at most one pair at distance one or two**. This statement refers to the indicated origins and placements. No claim of isometry novelty is made.

The eight column sizes are $(83,85,87,87,87,85,83,85)$. Among 1,792 squares, 301 contain one edge and 1,491 contain three. The [independent checker](check.py) also counts cycles by common neighbours, obtains zero, and finds three cycles when the missing joining edge $(0,128)$ is added. Its [receipt](check.json) lists 43 disjoint common horizontal edges, certifying that at most 85 joining edges are possible with these two fixed final sides.

## Why the search suffices

Fix any two sources, relative placement and two chosen squares. Maximize the total edge count, breaking ties by maximizing the number of horizontal edges. At each of the four centres on either side the incident horizontal edges must then be a maximum-cardinality choice given all other horizontal edges. A better choice gains at least one edge. Removing the joining edge at this centre, if present, prevents every new square crossing between the sides. The total would increase or the tie would improve. Similarly, if an edit loses $r>0$ horizontal edges compared with its source and the lost source edges can be covered by at most $r$ centres, restoring the source and removing those joining edges would improve the optimum. This eliminates every loss of at least four. These reductions retain some maximizing graph without assuming that the original stars are optimal.

[The first enumeration](local.cpp) tries the 15 proper subsets of four internal square edges. At each centre it varies the five external edges. For a square with two external axes, the two other edges are fixed. For a square with one external and one internal axis, the opposite internal edge is fixed. These conditions and the internal square test are exhaustive. The enumeration keeps choices that can still attain the single-star maximum. It then checks the full star with either, both or neither incident internal edge taken, and applies the restoration test.

[The second enumeration](review.cpp) builds all actual squares meeting a centre, discards those with a fixed missing edge and asks for a set of mutable missing edges hitting the rest. It branches on the first unhit square, excluding earlier choices on subsequent branches. A lexicographic optimum must be inclusion-minimal as a hitting set, otherwise one star would admit an extra edge. Thus stopping as soon as all squares are hit is sufficient. Each full-star optimality check solves a smaller hitting problem with external choices held fixed. Both enumerations retain the original graph as well. The resulting sets agree **as full edge words** for all 33,600 distinct input-face and square combinations.

For an edited face $L$ and its source $L_0$ assign the credit $e(L)+\tau(L_0\setminus L)$, where $\tau$ is minimum vertex cover size. Define the right credit similarly. If the original common graph has a matching of size $m$, the total after the edits is at most the two credits plus $128-m$. Indeed, remove from the joining set the two covers of lost source edges. It is now independent in the original common graph, and therefore misses at least $m$ sites. Use first the maximum credits over the two source families and then the individual credits. Where these bounds do not suffice, find disjoint edges in the actual edited common graph. Each disjoint edge costs one joining site. For constructing an optimizer the complementary maximum independent set is obtained by alternating reachability.

## Coverage and costs

The primary computation uses even vertices with bit 0 dropped, a Gray-code translation sweep and bipartite matching for deleted-edge cover sizes by Kőnig's theorem. It tested 2,090,188,800 original placements counting repeated occurrences, refined 2,389 and tested 2,830,362,938 edited pairs. It also seeks 682-edge outputs in selected ties to improve the smaller of the two edit distances. **It does not maximize this distance globally.**

The [alternative](direct.cpp) uses the hitting-set enumerator, explicit vertex-cover branching on deleted source edges, bit 6 dropped from even vertices, inverse coordinate maps and direct translation. It does not import the primary C++ programs. Each unordered source pair including repetitions needs only one order, since swapping the sides inverts the relative motion. It tested all $50\cdot51/2\cdot 7!\cdot128=822,528,000$ placements using 269,176 variants summed over the 50 source faces. It refined 682 placements, testing 1,000,678,787 edited pairs. Every comparison certified the upper bound. This is native exhaustive computation. Neither enumeration is a Lean kernel proof or a universal bound for $Q_8$.

Run in this directory with standard Python and g++ supporting C++20. The final argument of each search is the executable wall-time limit in seconds, which can be increased on slower hardware. The scripts read the frozen receipts. Do not disable assertions.

    python3 -B check.py
    python3 -B review.py 1 120
    python3 -B direct.py 120
    python3 -B run.py 5 180

The main search, full variant comparison and independent search used 54.45, 2.95 and 20.25 CPU seconds respectively, including compilation on the tested x86-64 machine. The largest reported child RSS was 312,584 KiB. The earlier single-input trial took 4.96 CPU seconds. No GPU, paid service, or randomly sampled placements are required. The primary tie order and witness can be compiler-dependent. [release.txt](release.txt) lists the runtime files relative to the `jsp-000102` directory.
