# Dense six-faces at edges in the 88-edge direction

Consider any eight-cube graph with direction counts $(88,85,85,85,85,85,85,85)$. Call the direction of size 88 heavy and the others light. A six-face is dense if it contains at least 129 selected edges. Count only six-faces obtained by fixing two light coordinates. Each such face contains 32 geometric edges in the heavy direction. A geometric edge specifies a position, whether selected or absent.

Exactly one of these alternatives holds.

1. Some heavy-direction geometric edge belongs to at least seven dense six-faces with two light normals.
2. Each of the 21 pairs of light coordinates has exactly one dense six-face. After reversing some light coordinates, the marks form a regular tournament on the seven coordinates. For the arrow $i\to j$ the unique dense quadrant fixes $x_i=1,x_j=0$. There are three possibilities up to relabeling. Every heavy-direction position then belongs to at most six of these dense six-faces.

The dichotomy needs only the direction counts. If the graph is square-free and the second alternative holds, all fourteen light-normal seven-faces have between 296 and 302 edges. In particular, any light-normal facet with 303 or 304 edges forces the first alternative. This further bound uses the published six-cube maximum of 132. The first alternative permits many patterns of dense faces, and the 683-edge existence question remains open.

## Physical counts

The four six-faces with fixed normal coordinates $i,j$ partition the edges in all six other directions. For each light pair their total is $683-85-85=513$. At least one of the four has 129 or more edges. The 128 positions of heavy-direction edges are indexed by $x\in\{0,1\}^7$, the common light coordinates of their two endpoints. A marked six-face contains a given position exactly when its two prescribed bits agree with $x$. An assignment meeting seven marks therefore identifies seven distinct faces through one physical edge.

## Why a regular tournament is the only exception

Choose one marked quadrant from each pair. Use signs $x_i\in\{-1,1\}$, and write $a_{ij}$ for the sign specified at coordinate $i$ by the pair with $j$. Let $F(x)$ count the chosen marks compatible with $x$. With $b_{ij}=a_{ij}a_{ji}$,

$$
4F(x)=21+\sum_i\Big(\sum_{j\ne i}a_{ij}\Big)x_i+
  \sum_{i<j}b_{ij}x_i x_j .
$$

Suppose a triangle has positive product of its three $b$ signs. Choose signs on its three vertices so that all three corresponding quadratic terms equal $+1$. Split the other four vertices into two pairs. Choose relative signs in each pair so that its internal term equals $+1$. Independently flip both signs within each pair together with probability one half. Every term from one group to another has mean zero. The quadratic sum has mean $3+1+1=5$, so some assignment attains at least five. Then $F(x)+F(-x)\ge(21+5)/2=13$. One of these positions meets at least seven chosen marks.

Otherwise every triangle has negative sign product. Fix vertex 0 and switch signs at the other vertices by the factors $-b_{0i}$. The transformed $b_{ij}$ are all $-1$, including pairs incident to 0. Each mark now prescribes two opposite bits. Orient its pair from the positive to the negative end. For positive vertex set $S$, the score counts arrows from $S$ to its complement. Suppose every such count is at most six. A cut with sides of sizes three and four has twelve crossing arrows, hence six go in each direction. The smaller side has combined outdegree $6+\binom32=9$. Comparing triples differing in one vertex shows that all seven outdegrees coincide, so all are three.

In a regular tournament a set $S$ of size $s$ has $3s-\binom{s}{2}=s(7-s)/2$ outgoing arrows. The maximum is six, attained by every three- and four-set. If any original pair supplied a second dense quadrant, choose a three- or four-set realizing that extra quadrant. At that position the 21 chosen marks already contribute six. This proves the dichotomy for the full collection of dense quadrants. There are 70 positions attaining six in the tournament case, so at least 30 of the 88 *selected* heavy-direction edges attain six there.

## The seven-facet bound

Fix either bit of a light coordinate $i$ in the tournament case. Exactly three chosen marks incident to $i$ agree with that bit, by regularity. Of that seven-facet's 12 six-faces with another light normal, exactly three can exceed 128 edges. Its two remaining six-faces, with heavy normals, may also exceed 128. Each edge in a seven-cube lies in six of its 14 six-faces. Hence $6e\le5\cdot132+9\cdot128=1812$, and $e\le302$. Its opposite facet contains $598-e$ edges, giving $e\ge296$. We use the upper bound of Harborth and Nienborg, *Maximum number of edges in a six-cube without four-cycles* (1994), as reported in [Minamoto, v5](https://arxiv.org/abs/2603.29127v5).

If a light-normal facet has 302 edges in the tournament case, all five potentially dense faces have 132 edges and the other nine have 128. The heavy direction within that facet has $302-2\cdot132=38$ edges. Three light directions have $302-132-128=42$ each, and the other three have $302-2\cdot128=46$ each. Its opposite facet consequently has horizontal direction counts $50,43,43,43,39,39,39$, with 50 in the heavy direction.

## Independent verification

Run `python3 -B replay.py` in this directory on Linux or WSL with C++20 and GCC. The verifier normalizes the six signs incident to a fixed vertex, then checks all $2^{15}$ remaining sign matrices on all 64 assignments up to common reversal. Exactly one normalized matrix has quadratic maximum at most three. In that system the program separately checks all $2^{21}$ tournaments against the directed cuts until it finds seven marks or exhausts all 128 assignments. Exactly 2,640 labeled tournaments survive. Relabeling gives three orbits of sizes 240, 720 and 1,680.

An independent geometry check uses the 683-edge, one-square stage-57 graph. It tests all 1,792 squares and counts the physical edges in every six-face under consideration. This graph has 29 dense light-pair six-faces. One heavy-direction position lies in 14 and is selected in this example. This controls the physical incidence calculation; the graph has one four-cycle. The native replay including compilation took 0.7733 CPU seconds and 1.6314 wall seconds. `receipt.json` records the input hash and full histograms.

## Lean verification on physical edge masks

Run `python -B lean_replay.py --lean /absolute/path/to/lean` with Lean 4.19.0. It checks the seven locked sources, compiles them serially into an empty temporary directory and inspects all printed axiom reports. `lean-cold.json` includes each input digest and the measured resource use.

**`Unique59.physicalDichotomy`** starts with a Boolean physical edge predicate, 683 selected edges, and direction counts 85 on axes 0 through 6. Axis 7 is the heavy axis. Either there is a lower vertex $v<128$ whose heavy edge $(v,v+128)$ lies in at least seven qualifying six-faces, or each normal pair has exactly one qualifying quadrant and a simultaneous coordinate switch converts its 21 marks to a tournament of outdegree three at every vertex. This declaration is the disjunction as stated. The reverse implication that the regular configuration meets a maximum of six follows from the cut formula above. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

- `Dense59.denseQuadrant` proves the 513 count and existence of a 129-edge cell on the actual list of cube edges. `DenseTriangle59.canonicalGood` constructs compatible marks for this implication, by taking the first qualifying quadrant independently in each pair.
- `Triangle59.positiveTriangle` checks the positive-triangle averaging argument on all 21 pair marks. The eight flips of the three blocks hit each of the five internal edges four times and each of the sixteen crossing edges twice. Their total is 52. `DenseTriangle59.physicalPositive` converts the resulting assignment into an actual heavy-edge position and counts all physically dense faces through it.
- `Global59.trianglesNegative` proves the absence of every positive triangle through the chosen anchor under a cap of six, covering all fifteen placements of its other two vertices. `Global59.normalizedOpposite` constructs a single switch turning all marked pairs into opposite bits.
- `Tournament59.tripleSum` gives another proof of regularity. For a given vertex $v$, sum the outgoing cuts over the 15 triples containing it. Every arc leaving $v$ contributes ten, every arc into $v$ contributes zero, and the 15 other arcs contribute four each. A cap of six yields $10d^+(v)+60\le90$. Applying this to the reversed tournament yields $d^-(v)\le3$. `Tournament59.regularOfCuts` concludes $d^+(v)=3$ at every vertex, and `Global59.physicalRegular` applies this to arbitrary admissible marks.
- `Unique59.uniqueOfCap` proves the uniqueness of the qualifying quadrant on every pair. Each of the 15 cuts through $v$ must reach six in the preceding sum. Every prescribed pair of bits is realized by such a triple for some $v$, so any additional qualifying quadrant violates the cap.

The three tournament isometry types and the disposition of five potentially large six-faces in the 302-edge facet bound have separate native/analytic evidence. The kernel checks the last numerical implication in `Dense59.facetCap` subject to that disposition. The published six-cube ceiling is only needed for that additional consequence.
