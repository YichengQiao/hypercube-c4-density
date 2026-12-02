# Necessary sign changes in the regular A charts

Consider a square-free 683-edge graph with direction counts $(88,85^7)$ in the regular tournament alternative of stages 59–60. Project its missing heavy-direction edges to the light seven-cube, obtaining $M\subset Q_7$, $|M|=40$. Say that a coordinate is *unate* if flipping that coordinate, if necessary, makes the indicator of $M$ nonincreasing along all its parallel edges. A coordinate is *bidirectional* if both strict changes occur. Complementing $M$ interchanges the signs and preserves unateness.

**Result.** Each of the three regular charts has at least two bidirectional light coordinates. If its largest light-pair six-face has 129 edges, at least four light coordinates are bidirectional. These conclusions concern every physical graph in the stated classes. They place no restriction on horizontal edges in advance. The regular charts and their 129-edge case remain open. The inputs from stage 60 are the lower bound 125 on every light-pair six-face, and, in the 129 case, sizes exactly 128 or 129 and heavy edge counts 39, 44 or 49 in light-normal seven-faces. These inputs use the known six-cube extremal bound of 132.

## Physical upper bounds

A light-pair six-face is a pair of five-cubes with heavy-direction joining edges. Let $Y$ consist of its $u$ missing joining positions. Each of the 80 five-cube edges contributes at most one horizontal edge unless at least one endpoint belongs to $Y$. The number of edges touching $Y$ is $5u-e(Y)$, where $e(Y)$ counts its internal edges. The six-face size $s$ therefore satisfies
\[
s\le112+4u-e(Y),\qquad s\le 144-u .
\]
The second inequality uses at most 56 edges in each five-cube. Only the first inequality is needed for our exclusions. It implies $u\ge4$ if $s\ge125$, and $u\ge5$ if $s=129$. If $s\ge128$ and $Y$ is connected, then $e(Y)\ge u-1$ and $u\ge5$.

## Every regular chart

Suppose six coordinates are unate. Reorient them to make the two sections $I,J$ in the other coordinate downsets on six variables. Both contain the empty set and all six singletons: for each of the six coordinates its positive side in each section contains at least four points by the physical upper bound. For every pair of the six coordinates, the positive-positive quadrant contains at least four points across both sections. Consequently its two-set occurs in at least one downset and the total pair incidences across the two downsets are at least $4\binom62=60$.

There are 26 positions left after the two roots and twelve singletons. At least 15 are pairs. There are at most eleven positions of rank at least three, so a five-set cannot occur (within one five-set are sixteen subsets of rank at least three). Write $p,t,f$ for the total numbers of sets of ranks two, three and four in the two labeled sections. Then $p+t+f=26$, $p\ge15$, and $p+3t+6f\ge60$. These inequalities require $f\ge4$, hence $t\le7$. If both sections have a four-set they supply at least eight triples. Otherwise a single section has at least three distinct four-sets; each contains four triples, and any two share at most one triple. These supply at least nine. Both alternatives contradict $t\le7$.

A second implementation enumerated all 7,828,354 six-variable downsets and recorded the maximum total pair incidences for each admissible cardinality and coordinate minima. For two independently selected sections of total size 40, the maximum is 47. This deliberately relaxes the joint requirements. See `six.cpp` and `six.json`.

## The case with maximum 129

The two one-coordinate marginals of $M$ are $(15,25)$ or $(20,20)$, up to reversal, by the heavy edge counts above. A balanced unate coordinate is ignored on every fiber. If some other coordinate is biased, an ignored coordinate would force both sides of the other coordinate to have even sizes, whereas 15 and 25 are odd. If all marginals are balanced, four unate coordinates would be four ignored coordinates, forcing $16$ to divide 40. Thus if four coordinates were unate, all four could be oriented downward and would have exactly 15 occurrences of a one in $M$. Relabel them as the low four bits. The other three coordinates can be flipped and permuted to give ordered smaller marginals $A,B,C\in\{15,20\}$. These normalizations preserve the lower bound of 128 on every light-pair six-face, regardless of where the 129 quadrants move.

The eight remaining sections are downsets of $Q_4$. For any fixed two of the last three coordinates the two corresponding downsets together are connected whenever nonempty. Each nonempty downset contains the shared low-bit origin and the two origins are joined by an edge. Consequently all twelve such five-cube sections of $M$ have size at least five. In each downset its number of internal edges equals the sum of the four coordinate counts, since every one bit can be removed. The eight internal-edge counts therefore total $4\cdot15=60$. Equivalently their four-dimensional boundaries total 40. For sizes $n_0,\ldots,n_7$, a necessary condition is
\[
\sum_{j=0}^7 (4n_j-2H(n_j))\le40,\qquad
H(n)=\sum_{k=0}^{n-1}\operatorname{popcount}(k).
\]
The recursive split of the cube bounds internal edges by $H(n)$; the small-dimensional proof in `Boundary61.lean` verifies every required inequality. The second enumeration obtains the same upper bound directly from its full downset table.

The first program enumerates the four free entries of a $2\times2\times2$ occupancy table. The four remaining entries follow from total 40 and the three designated marginals. Exactly 29 tables survive. All 168 downsets of $Q_4$ are constructed by nesting their opposite halves. A join on the four exact marginal sums recovers 960 configurations of the heavy-direction positions. Every one violates $112+4u-e(Y)\ge128$ on a physical six-face. The free coordinates were only sorted by their marginal values; configurations within tied rows can repeat up to isometry. The enumeration needs only full coverage.

The independent program enumerates all 65,536 four-cube masks and tests down-closure explicitly. It constructs the occupancy table as two independently generated $2\times2$ slices. It drops the connectedness reduction, allows sections of size four, and obtains 56 tables and 2,640 labeled configurations. For every configuration it counts the 32 joining edges and physical endpoint permissions on the 80 horizontal positions. Again zero pass. The two programs share only the theorem hypotheses and basic cube indexing.

For an additional orientation-independent count, let $k$ be the number of biased coordinates. The sum of the absolute directional imbalances is $10k$. After orienting the favorable signs, let $b$ count reverse changes, so that total edge boundary is $10k+2b$. Removing one coordinate gives two six-cube sections whose boundary sum is at least 76 for sizes $15,25$ and 80 for $20,20$. Each boundary edge survives six of the seven removals. Thus $6(10k+2b)\ge76k+80(7-k)$ and $b\ge10$. Removing *any two* coordinates leaves boundary at least 66, 68 or 56 according as both, one or neither is biased, using the four five-cube volumes, each at least four. Among the five remaining coordinates, even the best orientation has at least three reverse changes.

## Sharpness of the projection test

`control.json` gives the 128-bit mask `000f00370700ff003700551100ff0001` for 40 missing heavy edges. Its three unate axes are exactly 0,1,2. It satisfies the seven heavy marginals and both displayed physical upper bounds on all 84 light-pair six-faces, assigning demands 128 and 129 according to regular chart 17976. The least capacity slack is zero. The full physical scan in `control.py` is independent of the fixed-seed search in `control.cpp`. This certifies that these marginal and per-face capacity tests alone cannot exclude the entire three-unate case. Existence of compatible horizontal edges is open.

## Replay and kernel scope

Run the standard-library Python replay from this directory. GNU/Linux and WSL can also run the separate C++ six-variable enumeration. Lean 4.19.0 recompiles two standalone modules in a temporary directory.

```sh
python3 -B replay.py
python3 -B replay.py --cxx g++ --lean /absolute/path/to/lean
```

`Boundary61.internalBound` proves the upper bound for every vertex subset of cubes up to dimension six from the physical recursion for internal edges and the size of overlap of opposite halves. `Boundary61.sixSlices` and `Boundary61.fiveSlices` verify the finite boundary minima; `Boundary61.squareCharge` proves the single-square charging inequality; `Boundary61.fiveFace` and `Boundary61.uniformFour` certify integer implications. `Rank61.masks`, `Rank61.threeCover` and `Rank61.twoLayerIncidence` verify the small shadow calculation and the arithmetic contradiction for two colored layers. Applying these pieces to facets and proving the claimed four-unate exclusion use the written proof and two native enumerations. `kernel.json` records the executable version, hashes and actual printed axioms. The native results are separate from the Lean kernel.

