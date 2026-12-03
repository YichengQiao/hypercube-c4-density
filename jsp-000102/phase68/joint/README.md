# A seven-cube with 53 selected edges in one direction

Fix one direction of a square-free seven-cube and suppose it has 53 selected edges. The other six directions have **at most 244 edges in total**. The accompanying physical construction attains 244. The proof here covers the step from any graph at 245 ordinary edges to the 355 marked terminal formulas. Deleting ordinary edges reduces every larger counterexample to 245 without changing the 53 fixed-direction edges. [Terminal proof directory](../eleven/) · [Physical SAT bridge](../h11sat/) · [297-edge construction](../construction/h11-297.edges)

For a square-free eight-cube of profile A, take a light-normal seven-facet. Its six ordinary directions and those of the opposite facet sum to \(6\cdot85=510\). The opposite two horizontal six-cubes contain at most \(2\cdot132=264\) edges. Thus at least 246 ordinary edges lie in the chosen facet. If at most 11 of its 64 heavy edges were absent, deleting selected heavy edges down to precisely 53 would contradict the seven-cube result. Every such facet therefore has **at least 12 missing heavy edges**. This application uses the ordinary six-cube edge bound in addition to the seven-cube theorem.

## The first two projections

Write \(H\subset Q_6\) for the eleven absent vertical addresses and \(e_i\) for the horizontal direction counts summed over the two six-cube layers. In each direction \(i\) there are 32 horizontal slots. Using both layer copies at a slot requires at least one of its endpoint addresses to belong to \(H\). As the 32 slots in a direction are a matching, \(e_i\le32+11=43\).

Choose any four ordinary directions. Their four parallel horizontal address four-cubes partition all slots in those directions. One address four-cube with \(t\) holes gives a genuine five-cube, with \(16-t\) vertical edges and horizontal edge count \(e\). It satisfies \(e\le36+2t\).

* For \(t\le2\), charging doubled slots on each of the four axes gives \(e\le32+4t\).
* For \(t\ge4\), the five-cube maximum gives \(e\le56-16+t=40+t\).
* For \(t=3\), the vertical count is 13. Every coordinate of every 56-edge five-cube has size 8, 10 or 12, so the five-cube has at most 55 edges and \(e\le42\). The census has 11 optimal isometry classes. [Five-cube census](../../phase63/nextfaces/README.md)

Summing yields \(\sum_{i\in I} e_i\le166\) for every set \(I\) of four ordinary axes. At 245 horizontal edges, sorting the six integers gives 71 possibilities under the individual cap, of which 13 satisfy this four-coordinate bound. At 246 edges the corresponding counts are 58 and 9. No opposite graph or eight-cube profile is used.

## Reducing the physical hole sets

Take a least ordinary direction as the sixth bit of the address. The other five directions have at least 205 selected edges, both at total 245 and at total 246. Swapping the two halves of the distinguished bit permits choosing the one with fewer holes as the lower half. The two five-dimensional hole counts are \(k\) and \(11-k\).

For \(k\le3\) the horizontal contribution of the small half is at most \(80+5k\), by the doubled-slot bound. The larger half, together with its retained vertical edges, is a square-free six-cube. Its horizontal contribution is at most \(132-[32-(11-k)]=111-k\). The sum is at most \(191+4k\le203\). Thus the only possibilities are \(4+7\) and \(5+6\).

For a five-dimensional half with \(t\) holes, let \(B\) denote its horizontal count. The general bounds include \(B\le80+5t\), \(B\le100+t\), and \(B\le98+t\) when \(t\le6\). The last bound follows from a second, distinct use of the six-cube catalogue. A 131- or 132-edge six-cube has no direction of size 26 or more, as verified on the 12,114 and 122 physical edge tables respectively. The vertical direction of this particular six-cube has \(32-t\ge26\). These high six-cubes are pieces *within* the seven-cube. [Physical catalogue](../../phase64/censuscheck/README.md) · [Recorded axis scan](unrestricted.json)

For \(j=1,\ldots,4\), let \(T_j(M)\) be the largest horizontal edge count over two square-free \(Q_j\) layers when the missing vertical addresses are the \(j\)-cube mask \(M\). Each extent-\(j\) face uses its actual mask. We use the complete prior tables for the \(2^{2^j}\) masks, verified by two physical-layer algorithms. Slots are listed in increasing vertex order. [Original calculation](../../phase63/localproof/README.md) · [Capacity input](../../phase63/transfer/caps.txt)

Splitting a five-dimensional half into its ten four-faces and summing their \(T_4\) bounds counts each horizontal edge four times. In particular a five-hole half has \(B\le102\): in each of five coordinate splits the sum across the two four-faces is at most 82, since the upper bounds for \(t=0,1,2,3,4,5\) are \(32,36,40,42,44,44\). Thus \(4B\le410\). A four-hole half has \(B\le100\), a six-hole half \(B\le104\), and a seven-hole half \(B\le107\). Since the two halves must carry at least 205 edges, their bounds must individually reach 98 and 105 for the \(4+7\) case or 101 and 103 for the \(5+6\) case. The programs also require the sum of their two individual bounds to reach the actual five-coordinate quota.

For every remaining combined 64-bit mask, for every nonempty ordinary-axis set \(I\) of size at most four, sum the capacities \(T_{|I|}\) on all parallel pieces. If this sum falls short of \(\sum_{i\in I}e_i\), the mask and quotas are excluded. There are \(6+15+20+15=56\) choices of \(I\). These are all necessary tests on one actual graph; they permit the different local maximizers to disagree.

## Independent labelled enumeration and terminal coverage

The first enumeration normalizes the smaller five-dimensional mask under its 32 translations and 120 coordinate permutations. It uses no orbit reduction on the larger half and tries every distinct ordering of the remaining five direction counts after this normalization. At 245 the resulting [main packet](../eleven/lower.json.gz) has 3,182 distinct marked rows. At 246 the [packet](physical.json) contains 83 marked rows on 55 distinct 64-bit masks.

The second enumeration in [blind.cpp](blind.cpp) uses **no orbit pruning on either five-dimensional mask**. It first fixes the order of the five remaining directional counts. This loses no candidates because every labelled mask on each side is tried. It enumerates every relevant \(k\)-subset by ordinary recursion on the 32 vertices, independently precomputes physical face vertex lists, combines the two half-projections and tests the same necessary capacities. It does not use BMI2 instructions or the first generator. For verification alone it expands the published packet under all small-side translations and all permutations carrying its marked direction counts to the fixed ordering. It compares **sets of actual 64-bit words**, separately for every target. No numerical optimum or hash equality substitutes for this comparison. The upstream capacity file and its bit convention are shared inputs.

| Target horizontal edges | Sorted direction profiles after the two elementary bounds | Admissible half-mask pairs tested, counted across profiles | Labelled masks surviving at fixed directional orders | Marked packet rows |
|---:|---:|---:|---:|---:|
| 245 | 13 | 1,166,380,800 | 104,352 | 3,182 |
| 246 | 9 | 323,009,280 | 17,184 | 83 |

For the final 245-edge reduction we independently sort each input's directions and generate each of the 355 proof orbits by the six translations and adjacent coordinate interchanges in equal-degree blocks. The 355 orbits are disjoint and give 211,776 images on the sorted direction charts. Their intersections with the marked packet recover every multiplicity, and the union covers all 3,182 marked rows. These quantities count different populations. Each verified SAT instance fixes one physical hole mask, permits any two horizontal six-cube layers with no squares, enforces the marked quotas, and forbids doubling a slot at two selected vertical endpoints. The proof team checked all 355 refutations. [Independent geometric census](at245.json) · [Orbit comparison](orbits.json) · [Proof ledger](../eleven/245.json)

## Reproduction and certificate boundaries

From this directory, with Python 3.10+ and a C++20 compiler on Linux or WSL, run:

~~~sh
python3 -B catalogues.py
python3 -B at245.py
python3 -B orbits.py
python3 -B unrestricted.py
~~~

The recorded no-orbit 245 search took **7.438 CPU seconds** and the independent orbit comparison 0.469 CPU seconds. The 246 search initially took 17.685 CPU seconds before the upper half-masks were ordered by bound. The replay checks the receipts without writing them. The initial exploratory [two opposite-facet audit](blind.json) also treats 247 horizontal edges, and [check.py](check.py) checks the four phase-67 far-facet examples and the weighted four-coordinate projections. The four examples are ruled out by the single-coordinate or four-coordinate inequalities alone. The optional [integer prices](prices.json) exclude 61 of the 83 marked 246 cases even before the physical refutations. Run `python3 -B jointlp.py` to verify these prices without an optimizer.

The separate catalogue scan reconstructs ordinary vertex endpoints for every stored edge and checks each physical direction and all coordinate squares. It reads the actual three graph files. On 56 edges the five-cube axis values are \(\{8,10,12\}\); on 131 and 132 edges the six-cube axis values are respectively \(\{19,\ldots,25\}\) and \(\{20,\ldots,25\}\). This scan took 0.097 CPU seconds. The upstream completeness argument fixes a least six-cube axis, places the smaller five-cube layer in its representative orbit, tries every labelled upper layer and enumerates all legal joining sets by vertex cover in the two layers' common edges. The two independent rooted reconstructions and their orbit audit cover 543,928,320 labelled graphs with 131 edges and 3,375,360 with 132. [Raw-word scan](catalogues.py) · [Three input hashes and all spectra](catalogues.json) · [Completeness and original replay commands](../../phase64/censuscheck/README.md)

Lean 4.19 compiled the following modules. Slots68.nearColumn prices the actual matching of slots in a chosen direction and gives the bound \(32+h\). Slots68.every42 transports the corresponding opposite-facet bound in an A graph to arbitrary distinct heavy and light axes. Four68.localFour proves the four-coordinate bound on genuine physical slots, with the two induced five-cube facts made explicit in FiveFacts. Four68.physical174 is the corresponding opposite-facet corollary. Margin68.all245 and all246 cover the sorted *natural-number* spectra, while Margin68.fourOrFive, fiveNeed245 and thresholds justify the intermediate scalar cuts. Some finite address and spectrum tables use Lean.ofReduceBool. The physical-mask generation, exhaustive comparison and orbit reduction are native certificate steps. They are kept distinct from the Lean local inequalities and the separate SAT-to-proof bridge. [One-coordinate Lean source](Slots68.lean) · [Four-coordinate source](Four68.lean) · [Integer coverage source](Margin68.lean)

For every subset of the six ordinary axes, `Slices68.partition` proves that its physical edge count is the sum over the parallel faces. The address mask and little-endian hole word are explicit. The theorem `Slices68.project` deduces the exact necessary subset inequality used in the native run from the individual table bound on each induced pair of layers. Its reported axioms are `propext`, `Lean.ofReduceBool` and `Quot.sound`. The local capacity table is a separately audited input. The endpoint theorem `Holes68.H245.noPhysicalBoard` covers all 355 normalized physical boards. Transforming all 11-hole words into the 355 normalized boards uses the native labelled enumeration and independent orbit comparison described above. [Partition and projection](Slices68.lean) · [Finite endpoint and axioms](../h11sat/README.md)

