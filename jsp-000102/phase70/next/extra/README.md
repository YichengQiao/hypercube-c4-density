# The 105 + 112 case for a 248-edge near shore

Continue with the rooms $A,B,C,D$ and the 12- and 13-hole sides in the [247 analysis](../README.md), now assuming 248 horizontal edges on $A+B$. The same six–six split follows from the [300-edge census](../../../phase69/near248/README.md). This note **only** treats $c=105$, the lowest possible horizontal count in the seven-hole room. By the room capacities and the total 425, we must have $a=b=104$ and $d=112$. Thus the cut from $A$ to $B$ has 40 selected edges and its far counterpart has 45. In $D$ both five-cube sheets have 56 edges. This entire case is impossible.

## Count constraints

The six non-heavy axes of the near side have one of three unordered spectra. Removing a 40 leaves one of

$$ (40,40,40,44,44),\quad (40,40,42,42,44),\quad (40,42,42,42,42). $$

In both 56-edge sheets of $D$ every axis is even. Subtracting the near and $D$ counts from 85 thus gives an odd count on each axis of $C$. It lies between 19 and 23. The upper bound is the 16 ordinary slots of a direction plus seven holes. For the lower bound, split across that direction and apply the [five-cube capacities](../../../phase69/fivecuts/README.md) on the remaining four axes in both halves. For any split of seven holes, the two capacities sum to at most 86. Subtract this from 105.

The far non-heavy edge count of 262 splits across the heavy bit into two six-cubes. Each has at most 132 edges. The two possibilities are 131 + 131 and 132 + 130.

## Two 131-edge sheets

Mark the axis and side of a 56-edge $D$ face in each 131-edge representative. Order the two layers so the $C$-face sizes are increasing. The only size pairs summing to 105 are 51 + 54 and 52 + 53. Apply the residual counts above and try every permutation and translation of one sheet relative to the other. There are 386,664 and 34,187,972 eligible row-pair/permutation choices, respectively. Allowing all 32 translations gives 1,106,388,352 placements. On each, $C_0\cap C_1$ contains a matching of size at least eight. The missing heavy positions in $C$ have to cover this common graph, but there are just seven.

The fast matching test takes all common edges of a largest common direction, then successively takes free pairs in each remaining direction. The stored vertex mask of an edge subset on one direction gives precisely the endpoints of those disjoint edges. A pair can be added exactly when both its endpoints are still free. If this witness is too small, the code uses the bipartite augmenting-path implementation. Only a lower bound on the matching number is required.

## A 132-edge sheet and a 130-edge sheet

Put the 132-edge sheet first. Its $D_0$ face has 56 edges. Enumerating every such sheet and marked face gives 118 different $C_0$ faces up to signed coordinate permutation. We use this single normalization globally and restore every extension of each $C_0$ later. No 130-edge catalogue is needed.

For each fixed $C_0$ try every seven-element set $M$ of missing heavy positions in $C$. The second sheet $C_1$ can contain any edge absent in $C_0$, and edges of $C_0$ that meet $M$. Write $p$ for the number of edges of $C_0$ meeting $M$. A partial set that cannot reach 25 such edges is discarded. Each further position adds at most five. The allowed edges of $C_1$ number $80-|C_0|+p$, so exactly $p-25$ must be discarded. As long as there is a square, branch over deleting one of its four edges. If none remains and further deletions are needed, branch over a direction with an even combined column count if one exists, or over every remaining edge otherwise. At every step the largest possible odd column counts must all be at least 19 and sum to at least 105. These tests keep every valid pair. Deduplicating the edge sets at the 118 fixed roots gives 2,585 pairs.

Enumerate all first-sheet extensions of $C_0$ to a marked 132-edge cube with $|D_0|=56$. For $D_1$ try all 10,160 labelled 56-edge graphs. Keep only compatible ordinary quotas. If $k=|C_0|$, the required number of joins from $C_1$ to $D_1$ is $130-(105-k)-56=k-31$. Enumerate the independent sets of this size in $C_1\cap D_1$, and all independent sets of size 25 in $C_0\cap C_1$ for the heavy edges of $C$. The independence test is exactly the square condition on the relevant interface. Apply the [permitted positions and matching bound](../../deg/README.md) to $D$. There remain 5,739 configurations with its eleven heavy choices unresolved.

For the final outer matching test omit **all** heavy edges of $D$. This permits extra crossings and is safe for an upper bound. Each weak far graph has 287 edges. Put the ordinary axes in a fixed order sorting their required near counts. From all 74 near representatives generate every placement with sorted counts, including every permutation among equal counts, every translation and either orientation of the heavy bit. Deduplicate complete physical edge sets. The three profile lists have 73,728, 49,152 and 98,304 graphs, respectively.

For each weak far graph use all near graphs with its required profile. On the common graph take a matching greedily by direction. The natural order reaches at least 44 on 374,464,144 placements. Reversing the six ordinary directions before considering the heavy direction handles the remaining 368 placements. Each disjoint edge needs a missing crossing, so the required 85 of 128 crossings are impossible.

## Reproduction and scope

~~~sh
python3 -B replay.py
~~~

The command needs Linux/WSL, Python 3.10+, a C++17 compiler with the GNU 128-bit integer extension, the earlier high-edge catalogues and the [overlap library](../../deg/extend.cpp). It regenerates the entire computation in an empty temporary directory. The [receipt](receipt.json) binds the sources, intermediate lists and results. It took 22.955 CPU seconds, 27.191 seconds elapsed and 295,184 KiB peak child RSS including five fresh compilations. An earlier unoptimized development run of the extension stage was stopped at seven seconds. The replacement caches equal directional queries, and took 0.696 CPU seconds for that stage in the clean run.

These are native exhaustive checks conditional on the earlier catalogue and near-side classifications. They involve no new SAT refutations and carry no Lean claim. The cases $c=106,107$ are separate.
