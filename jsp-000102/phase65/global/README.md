# A directional congruence for three full vertices

**Theorem.** Let $G$ be a square-free 683-edge subgraph of $Q_8$. If three full vertices on one parity side have pair distances $4,6,6$, then some coordinate direction has **at most 83 edges**. This holds for either actual parity side and every placement of the three roots. The other side and the eight directional counts are unrestricted. In particular the distance pattern $4,6,6$ is impossible in all three candidate profiles with every axis at least 85. The source inequality and the complete physical Lean theorem are linked below. [Zhou et al., one-shore inequality at a signed six-face](https://github.com/zhelizhou/hypercube-c4/blob/47fa353234ddb9adeab83dd91abbae16e649a52b/q8/proof/six-face-bound.md) · [Unordered physical theorem](Transport65.lean)

Suppose a 683-edge graph with three full vertices on a side has direction counts $C=(86,86,86,85,85,85,85,85)$. Root distances $4,4,8$ are also impossible. At distances $4,4,6$, the unique coordinate on which one root differs from both others, with the other two roots at distance six, must have 86 edges. Equivalently, translating the vertex incident to both distance-four pairs to zero makes the two other supports have four elements each and a single common coordinate. That common coordinate must have 86 edges. [Canonical physical proofs](Profile65.lean)

## The face losses and their directional marginals

The previous three-root classification gives side degrees $5^{91}6^{34}8^3$ whenever at least one of the three distances exceeds four. It also proves that three full vertices on the same side exhaust the global allowance. Each edge is counted exactly once from this parity side. In the derivation below these degrees suffice, also when the three distances are $4,4,4$. [Physical classification](../../phase63/global/README.md) · [Earlier bound on full vertices](../../phase62/global/README.md)

In each of the 112 signed coordinate six-faces $F$, take the part belonging to the chosen global parity side, with 32 vertices. Put $S_F=\sum_v\binom{d_F(v)}3$, let $c_F$ count vertices of local degree six, and let $k_F$ count global full roots there. Every local degree is at least three. The cited inequality is $4S_F+2c_F\le632$. Directly at degrees three through six, $S_F=32+c_F+3t_F$ for an integer $t_F$. Define a signed-face loss
$$
6r_F=316-2S_F+2c_F-3k_F-3(k_F\bmod2).
$$
It is a nonnegative multiple of six. Indeed $316-2S_F-c_F-3(c_F\bmod2)$ is divisible by six using the residue for $S_F$ and the parity of $c_F$. The published inequality makes it nonnegative: when $c_F$ is odd, $2S_F+c_F$ is odd and congruent to one modulo three, so it is at most 313. The extra numerator in $6r_F$ is $3[c_F-k_F+(c_F\bmod2)-(k_F\bmod2)]$, a nonnegative multiple of six since $c_F\ge k_F$.

Let $O$ be the number of faces with $k_F$ odd, and let $R=\sum_Fr_F$. Each degree-six vertex is locally full in the one face fixing its two missing axes, and each full root is locally full in 28 faces. Each selected triple of edges at a vertex is in ten six-faces. Thus $\sum S_F=17580$, $\sum c_F=118$, $\sum k_F=84$, and $R=(72-O)/2$. The four possible geometries $444,446,448,466$ have $O=52,58,60,68$ and $R=10,7,6,2$. Here $466$ denotes the three cube distances. The earlier univariate loss identity was known. The projection below keeps a specified physical axis. [Previous total loss and root geometry](../../phase63/global/README.md)

Write $e_i$ for the true direction count, $m_i$ for the number of the 34 degree-six vertices missing direction $i$, and $L_i$ for the sum of $r_F$ over the 28 signed six-faces fixing $i$. Then $0\le L_i\le R$ and $\sum_iL_i=2R$. In any coordinate the three root bits either agree or one root differs. For axis $i$, let $a_i$ count other axes of a different nonconstant column type, with $a_i=0$ if $i$ itself is constant. On summing over the 28 faces fixing $i$:
$$
\begin{aligned}
  \sum_F S_F &=4(1577-6e_i+4m_i),\\
  \sum_F c_F &=21+m_i,\qquad \sum_F k_F=21,\qquad
  \sum_F(k_F\bmod2)=7+2a_i .
\end{aligned}
$$
For the first line, each chosen triple avoiding $i$ permits four choices of the second fixed coordinate. Among the vertices retaining $i$, losing it subtracts $\binom{d-1}2$ from the number of triples; $34-m_i$ have degree six and three have degree eight. For the last line, at fixed axes $i,j$ the four sign quadrants have three odd root counts precisely when those axes have different nonconstant types. Every other pair has one odd quadrant. Substituting gives the exact integer law
$$
             L_i=8e_i-635-5m_i-a_i,\qquad
             e_i\equiv2(a_i+L_i)\pmod5 .
$$
The identity and the raw total are proved on the actual edge function in Lean. [Physical reindexing](Axis65.lean)

At $466$ two nonconstant types have two coordinates each and the third has four. Hence four axes have $a_i=6$, four have $a_i=4$, and $R=2$. If every $e_i\ge84$, the three possibilities $L_i=0,1,2$ in the congruence give $e_i+3L_i\ge87$ for the former group and at least 88 for the latter. Summing requires $683+3(4)\ge700$, an impossibility. These single-axis equations alone permit minimum 83. In the $a_i=6$ group take four counts of 84 and $L_i=1$ on all four. In the other group take $83,88,88,88$ and zero losses. The assigned unit losses can be supported on two disjoint pairs of the first four axes. This is an arithmetic feasibility example.

At $448$ all eight $a_i$ are four. In profile C, a direction of size 85 needs $L_i\ge1$, and size 86 needs $L_i\ge4$. This requires at least $5+3(4)=17$, whereas $\sum_i L_i=12$. At $446$ six axes have $a_i=4$, one has six, and one zero. With all sizes initially at 85 their residue minima sum to ten. Raising a direction to 86 increases the minimum by three except at the axis of type $a_i=6$, where the minimum decreases by two. If that axis stays at 85, the sum is at least 19, while the available total is 14.

Enumerating labelled heavy-axis assignments under these single-axis restrictions yields the following numbers. Each candidate row includes the loss bound and sum, integrality, and $0\le m_i\le34$. The counts measure the surviving projection, and do not assert extendibility.

| Three-root distances | A, of 8 | B, of 56 | C, of 56 |
|---|---:|---:|---:|
| 444 | 8 | 56 | 56 |
| 446 | 8 | 56 | 21 |
| 448 | 8 | 56 | 0 |
| 466 | 0 | 0 | 0 |

## Two fixed axes

On the chosen side exactly $1792-[91\binom53+34\binom63+3\binom83]=34$ three-faces have no full three-star. Every three-face has at most one such star on that side. Let $H_i,H_{ij}$ count these 34 faces whose free directions contain $i$ or contain both $i,j$, respectively. Write $P_{ij}$ for the total loss on the four signed faces fixing $i,j$, let $m_{ij}$ count six-degree vertices missing exactly $i,j$, and let $t_{ij}$ indicate different nonconstant root column types. Then
$$
m_{ij}=H_i+H_j-H_{ij}-23+3t_{ij}+3P_{ij},\qquad
m_{ij}\le1+2t_{ij}+2P_{ij}.
$$
For the equality, summing $160-S_F$ on the four faces counts $34-H_i-H_j+H_{ij}$. On those faces $\sum c_F=3+m_{ij}$, $\sum k_F=3$, and $\sum(k_F\bmod2)=1+2t_{ij}$. For the inequality, each local full vertex beyond the global roots toggles the local parity. A toggle increasing the odd-set cardinality costs at least one unit of $P_{ij}$, as seen in the nonnegative difference in the loss formula. Starting with $1+2t_{ij}$ odd signs, $m_{ij}$ toggles therefore require $m_{ij}\le1+2t_{ij}+2P_{ij}$.

These unsigned two-axis conditions permit every projected loss assignment for $448$ in profile A. By symmetry mark axis 0 heavy in the first four-coordinate class. All seven light axes have $L_i\equiv1\pmod5$ and the heavy one $L_0\equiv0\pmod5$, with sum 12. Thus one axis receives five more than the minimum. If the heavy axis receives them, the pair-loss multigraph joins it to five light axes and joins the last two to each other, giving 21 labelled choices. If a light axis receives the five, the multigraph is its six-edge star on the light axes. This adds two representatives, according as the distinguished light axis is in the heavy axis's class or the other class. For all 23 choices, the archive gives 56 integer multiplicities of absent-star direction triples. Their exact sums satisfy every displayed pair bound. A one-thread mixed-integer solver found these arithmetic examples in 0.707 CPU seconds; the standard-library verifier verifies all 23 vectors directly. Retaining the signs or the physical positions may add restrictions. [Marginal certificates](pairs.json) · [Exact checker](pairs.py)

## Evidence and scope

Run from this directory with Python 3.10 or later. All verification uses the standard library and, for the formal statements, Lean 4.19.0 with Std.

~~~sh
python3 -B check.py
python3 -B construct.py
python3 -B pairs.py
python3 -B kernel.py --lean /absolute/path/to/lean
~~~

The independent Python program counts actual signed faces from stars and separately lists every three-face without a star. It verifies both ways to count six-face contributions on Minamoto's 682-edge graph, its 500-edge subgraph, one sparse physical control of each root geometry, and a constructed **660-edge** graph with full vertices at $0,15,243$ on the specified side. That construction has 16 vertices of degree four on the same side. A graph containing one coordinate square is rejected by the separate physical scan. The check and the deterministic 660-edge construction take approximately 0.27 and 0.17 CPU seconds. [Controls and direction projections](checked.json) · [660 physical edges](control.edges)

The formal result <code>Transport65.unordered466_le83</code> takes a true Q8 edge function, a parity side, an edge count of 683, square-freeness, three unordered physical roots at the designated distances, and Zhou's explicit six-face inequality. It infers the degree histogram and the axis with at most 83 edges. No prior coordinate normalization and no LP or SAT result enter this theorem. <code>Profile65.noC448</code> and <code>Profile65.pinnedC446</code> use the ordinary physical histogram, normalized roots and the same six-face premise. Translation of the first root to zero and permutation of the four column types supplies the marked normal forms. A clean build of eight modules from sources and an empty object directory took 119.282 CPU seconds and 120.224 elapsed seconds on Windows. Every printed theorem used only standard Lean axioms, without native reduction. The full external six-face certificate was replayed earlier. [External certificate receipt](../../phase61/upper/prior/q6.json) · [Fresh Lean build](kernel.json)

A bounded search also attempted an example with degrees restricted to $5,6,8$ and roots $466$. The first SAT test stopped after 30,153 conflicts (0.17 solver CPU seconds) without a decision. A separate local search for a five-edge star at every other vertex reached nine unresolved squares; its incomplete candidates are omitted from certificate data. The new exclusions concern the three-full branch. The full eight-dimensional existence decision remains open.
