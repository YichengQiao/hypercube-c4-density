# Full vertices in a 683-edge eight-cube

**Theorem.** Any square-free 683-edge graph in \(Q_8\) has at most three vertices of degree eight. If there are three, no two are adjacent and at most one vertex of the graph has degree one. The result applies to every arrangement of the eight direction counts. It uses the one-sided six-face inequality of Zhou and coauthors, a finite result that was previously replayed in this project. [Six-face proof and raw certificate](https://github.com/zhelizhou/hypercube-c4/blob/47fa353234ddb9adeab83dd91abbae16e649a52b/q8/proof/six-face-bound.md) · [Earlier verification](../../phase61/upper/prior/README.md)

## A two-sided degree charge

Let \(P,Q\) be the two vertex parity classes, \(h_P,h_Q\) the numbers of full vertices in them, and \(m\) the number of edges with two full endpoints. Write \(n_d(P)\) for the number of vertices of degree \(d\) in \(P\).

A full root \(x\) has eight distinct neighbours. At most one of the two continuations in each of the 28 coordinate pairs can be present. Thus the sum of its eight neighbour degrees is at most \(8+28=36\). Distinct full roots in \(P\) have disjoint neighbourhoods. A shared neighbour would put two full vertices at distance two, and all four edges of their common square would be present. These two facts were already proved in the project's earlier full-root argument. [Physical cube proof](Full62.lean)

For each such root, charge its neighbours \(y\) by \((5-d_y)_+\). Their sum is at least \(4+3k\) if \(k\) of them are full, since \(5+(3\,\mathbf1_{d_y=8})\le d_y+(5-d_y)_+\). Summing over the disjoint neighbourhoods gives
\[
   \sum_d (5-d)_+ n_d(P) \ \ge\ 4h_Q+3m. \tag{1}
\]
The summation may be reversed. The root bound of 36 and the charge 4 are simultaneously attained by an explicit square-free local graph. Take a full eight-star, orient the pairs of its eight directions by restricting the cyclic regular tournament on nine labels to eight labels, and select the continuation from the chosen endpoint of each pair. Its neighbour degrees are four 4s and four 5s. The control program checks all 1,792 squares. [Positive and negative controls](check.json)

For a square-free \(Q_6\) and one parity side let \(S=\sum\binom d3\), \(c=n_6\), and \(L=n_0+n_1+n_2\). The cited bound is \(4S+2c\le632+5L\). Sum it over the 112 coordinate six-faces, always taking the side of the fixed global parity. A global vertex of degree \(d\) is full on \(\binom d6\) of its incident faces, has local degree at most two on \(\ell_d=\sum_{j=0}^2\binom dj\binom{8-d}{6-j}\) of them, and each of its retained triples occurs in ten faces. Using \(\sum n_d=128\) and \(\sum dn_d=683\) on each side gives
\[
 \sum_d c_d n_d(P)\le1149,\quad
  (c_0,\ldots,c_8)=(735,534,333,177,66,0,0,105,345).
\]
The local identity used here is \(2c_d=40\binom d3+2\binom d6-5\ell_d-402d+1610\). The six-face inequality holds for all square-free graphs, including nonmaximal graphs.

Define \(r_d=c_d-345\mathbf1_{d=8}-66(5-d)_+\). Its values are \(405,270,135,45,0,0,0,105,0\). Applying (1) yields the stronger side-resolved inequality
\[
 345h_P+264h_Q+198m+\sum_d r_d n_d(P)\ \le\ 1149. \tag{2}
\]
Summing both sides gives \(609(h_P+h_Q)+396m\le2298\), which implies \(h_P+h_Q\le3\). For three full vertices and at least one full–full edge the sides must split \(2+1\), and the side with two already incurs \(690+264+198=1152\). For three full vertices the residual budgets in the two sides are 114 and 357 for a \(3+0\) split, or 195 and 276 for a \(2+1\) split. A leaf costs 270 residual units on its side, proving the last claim.

## What this adds to earlier bounds

For comparison, the stage-33 aggregate argument can be recovered directly here. Write q(d)=(d−5)(d−6)/2. Across the disjoint open neighbourhoods of all full vertices, count 8h vertices of total degree at most 36h. Exactly 2m of these are full. On the other 8h−2m vertices use q(d)≥5−d, giving at least 5(8h−2m)−(36h−16m)=4h+6m. Count every full vertex with its exact q(8)=3 and use q(d)≥0 elsewhere.

The prior aggregate inequality \(Q(G)\ge7(h_P+h_Q)+6m\), where \(Q(G)=\sum_v (d_v-5)(d_v-6)/2\), combined with the previous 239,830 ordered profile pairs, already implies the numerical bound of three. The proof above obtains it directly from a single external six-face inequality. The side-resolved price excludes the full–full adjacency that the aggregate calculation still permitted in 440 ordered profile pairs with three full vertices and full vertices on both sides.

A stronger profile-level test uses the actual multiset of degrees. The sum of the \(8h_Q\) smallest degrees in \(P\) must be at most \(36h_Q\), as they cost no more than the disjoint neighbourhoods of the \(h_Q\) roots. In the following table this test is used on both shores. It is checked twice, by sorting and by the exact formula for the sum of the \(k\) smallest entries \(d_i\):
\[
  \max_{t=0,\ldots,8} \left(kt-\sum_i(t-d_i)_+\right).
\]
A threshold at the \(k\)-th entry attains equality; for \(k=0\) use \(t=0\).

| Total full vertices | Stage 9 | Stage 9 plus stage 33 curvature | Both lower-tail tests |
|---:|---:|---:|---:|
| 0 | 89,235 | 89,235 | 89,235 |
| 1 | 90,926 | 90,852 | 83,116 |
| 2 | 44,757 | 43,513 | 26,160 |
| 3 | 12,468 | 8,528 | 850 |
| 4 | 2,215 | 0 | 0 |
| 5 | 220 | 0 | 0 |
| 6 | 9 | 0 | 0 |
| **All** | **239,830** | **232,128** | **199,361** |

The new row set lies inside the prior joint row set. It removes **32,767** further ordered pairs. All 687 previously surviving single-side types still have at least one partner. Of the 850 remaining three-full pairs, only eight contain a leaf. Rows are abstract integer profiles and carry no existence assertion. The stage-9 starting table additionally uses maximality, implied here by the published 683 upper bound, and the cited five-cube star polytope. These extra inputs enter the profile-table counts only. [Profile bit-vector hashes, inputs and counts](check.json)

## Formal statement and replay

`Lift62.atMostThree` applies to the actual eight-cube with edge code \(8\min(x,x\mathbin{\mathrm{xor}}2^i)+i\). Its premises are absence of a full coordinate square, degree sum 683 on the even vertices (each physical edge has one even endpoint), and the one-sided six-face star inequality on each physical six-face. The Lean kernel checks the equal degree sums, all 28 pairs of omitted directions, the four signs for each pair, the local star identities, disjointness, reindexing across the two shores and the final inequality. `Full62.full_iff_degree_eight` identifies the full-star Boolean with degree eight. The printed axiom lists use only standard Lean axioms. The source six-face result and its native proof traces are upstream. In a third module, `Leaf62.side` retains the 270-unit charge for each actual degree-one vertex. The terminal theorem `Leaf62.atMostOneLeaf` uses exactly the graph and six-face assumptions above and counts physical degree-one vertices over both parity classes when the total number of full vertices is three. [Local and two-shore proof](Full62.lean) · [Six-face averaging](Lift62.lean) · [Leaf refinement](Leaf62.lean) · [Kernel receipt](kernel.json)

From this directory run
~~~sh
python3 -B kernel.py --lean /absolute/path/to/lean
OPENBLAS_NUM_THREADS=1 python3 -B check.py
~~~
The clean Lean 4.19.0 single-threaded build used 68.969 CPU seconds and 69.740 elapsed seconds for all three modules with only the standard library. The numerical check uses NumPy and the stage-9 price inputs or their byte-identical copies in the stage-61 upper-bound directory. It includes both degree tests, certificate-source hashes, the physical 682-edge positive control, and an explicit four-edge negative control. Its initial run used 0.227 CPU seconds. An additional direction-specific global four-face price scan is described in the companion note. That price calculation assumes no seven-face bank. [Five-face price experiment](PRICING.md) · [Dated public evidence](SOURCES.md)

Neither the degree cutoff nor the global price identifies a 683-edge square-free graph or excludes all such graphs with counts \((88,85^7)\).
