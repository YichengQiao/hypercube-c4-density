# The sharp 40-edge interface at a three-hole intersection

Consider two six-cubes joined across a seventh direction, each with a common designated vertical direction. All three sets of squares (within either room and across the interface) must be free of four selected edges. If the first room has 29 vertical and 95 horizontal edges, and the second has 23 vertical and 109 horizontal edges, then the maximum number of joining edges is **40**. The upper bound uses the completeness of the 132-edge six-cube catalogue. [Explicit sharp graph](witness.edges) · [Catalogue scan](marked.json) · [Geometric theorem](Overlap69.lean) · [Formal scan and attainment](Marked69.lean)

## Application to the eight-cube

Suppose the eight directional counts are 88 and seven 85s. Choose two distinct light axes, each with a side containing exactly 12 of the 40 missing heavy edges. If the selected sides intersect in three missing heavy edges, the four six-cubes have 3, 9, 9, 19 holes. Their [five-direction capacities](../quarter/README.md) are 95, 109, 109, 112. Since these sum to the required $5\cdot85=425$, all four are attained. In either chosen seven-face, the six light directions contribute at least $6\cdot85-2\cdot132=246$ edges. Indeed, the opposite seven-face splits across the heavy direction into two six-cubes. This forces at least $246-95-109=42$ joining edges in the chosen face, a contradiction. The argument uses only the 56- and 132-edge ceilings, the three-hole slot bound and the 132-edge classification. It does not require a complete eight-cube classification or a bound for a five-hole room.

## Join bound

Write $a,b$ for the first and second rooms. Addresses $x$ belong to the five-cube, and $s_0(x),s_1(x)$ are the joining bits at the two layer positions. Call an ordinary slot *doubled* in a room if both layers select that edge. Each low-room slot $xy$ contributes at most $1+H(x)+H(y)$, where $H$ indicates a missing vertical edge of $a$. The sum of these upper bounds is $80+5\cdot3=95$. Thus every low hole has all five incident slots doubled. No two holes can be adjacent since their slot would have to contribute three. Nor can they be at distance two, since they would force an entire horizontal square in either layer.

Let $B(x)$ indicate a present vertical edge of $b$. The vertical joining square gives the pointwise nonnegative slack

$$D(x)=H(x)+(1-s_0(x))+(1-s_1(x))-B(x).$$

Its sum is $44-|s|$. A high-room address is *weak* if it has no incident doubled slot. The catalogue check below finds at most one weak address. Choose two nonweak low holes. At each, choose a high-room doubled slot incident there. The two chosen slots are disjoint because the low holes are at distance at least three. In each layer at least one of the two joins at the ends of that slot must be missing. Also at most one high vertical edge there is present. The slack over the two endpoints is therefore at least $1+2-1=2$. Summing over the disjoint slots gives $44-|s|\ge4$.

## Marked catalogue and symmetry

[The full six-cube catalogue](../../phase64/census/atlas132.json.gz) contains 122 rows. [Earlier coverage check](../../phase64/censuscheck/README.md) · [Raw axis words used in Lean](marked.txt). Row numbers and axes start at zero. Keep every pair of a row and a direction of size 23, even pairs equivalent by a stabilizer. There are 129 pairs. In 99 there is no weak address, and in 30 there is one. The independent Python check scans the doubled slots in the **original** labels. The Lean check swaps the marked direction with bit 5 and tests all 732 pairs conditionally on the marked count being 23.

A cube isometry taking the high room to a catalogue row takes the distinguished direction to some marked direction of that row. Apply it simultaneously to the low room and the joining bits. Then use the same swap of the marked direction with bit 5 in both rooms. A translation in the marked bit merely interchanges the two layers. All other translations and permutations preserve the test for a doubled slot. The theorem permits every low room and every join in these resulting coordinates. There is no independent normalization of the low room.

## Verification and scope

From this directory on Linux or WSL, run

~~~sh
python3 -B marked.py
python3 -B interface.py --budget 4000 --no-stop
python3 -B interface.py --crossing 40 --special --budget 5000
~~~

The first command uses only Python's standard library. It compares the 122 raw rows and the sharp graph with their archived inputs, checks the catalogue representatives and exhausts all 672 squares of the graph. The 296-edge graph has directional counts $(40,40,40,42,42,52,40)$ and 120 one-edge and 552 three-edge squares. Its high room is row 10, direction 5. The achieved 40 belongs to this **seven-dimensional** interface problem. A 41-edge positive control in this problem is impossible.

The last two commands use GCC. These provide a separate verification by CNF at the threshold 42 and a check of the positive example. Each CNF uses 32 low-hole bits, 64 absent-join bits and 160 low horizontal bits. The doubled-slot and separation properties proved above are necessary. The rest of the formula tests horizontal squares, shared-edge conflicts at the interface and nonnegative slack with sum at most two. The unary prefix gates compute “at least $j$” by the recurrence $y_j=p_j\lor(x\land p_{j-1})$, with the constant boundary cases. The [129 proofs](cross-42-129-4000.json.gz) contain each original formula hash and 2,007,793 bytes of DRAT in total, compressed with metadata to 650,516 bytes. The C checker validates every proof against its fresh formula. The discovery-and-check run took 7.518 CPU seconds. The three solver-free reruns used 0.042, 7.425 and 0.836 CPU seconds, respectively. The extra pilot records include budget-limited unknowns and play no part in the proof.

Use the [stage clean compiler](../clean.py) for Lean 4.19.0, or compile Quarter69, Overlap69 and Marked69 in that order, with graphs.edges, marked.txt and witness.edges beside the sources. The last two modules compiled in 5.54 and 1.80 seconds elapsed with the dependency already compiled. The Lean proof uses the direct geometric argument, so it needs no SAT translation or imported solver answer. The native checks introduce Lean.ofReduceBool alongside the usual Lean axioms. Overlap69.bound takes two physical graphs and their genuine interface bits. Marked69.catalogueBound replaces the weak-address hypothesis by the explicit high-room row and marked axis. Marked69.sharp checks both rooms, all joining squares and the relevant counts. The full eight-cube application is [Paper69.twoTwelves](../quadrants/Paper69.lean). It assumes marked coverage by the complete census and the four uniform small-cube bounds, then proves preservation of the weak-site count under the marked chart, the 246 threshold, the physical join identity and the overlap restriction. The DRAT files are checked in C.
