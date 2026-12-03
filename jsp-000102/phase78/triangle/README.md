# A sharp threshold for three simultaneous cuts

Let $G$ be any edge labelling by bits of the eight-cube. Let $\tau$ be its Hamming distance to the set of labellings with odd parity on every square. For a direction $i$, let $d_i$ be the least number of edits in the other directions required for odd parity on every square avoiding $i$, across both shores of the cut. For any three distinct directions,
$$ L=d_i+d_j+d_k\ \ge\ \min\{2\tau,33\}.$$
No box density or square-freeness hypothesis is needed. The constant 33 is best possible even among square-free graphs. In particular, using the [earlier distance bound](../../phase77/prior/39.md) $\tau\ge15$ for any square-free 683-edge graph, **every three cut distances sum to at least 30**. The earlier distance bound requires separate finite certificates.

## Small cuts

Let $E(n)$ bound the maximum number of induced edges on $n$ cube vertices. Take $E(0)=E(1)=0$ and
$$E(n)=\max_{1\le a\le n/2}(E(a)+E(n-a)+a).$$
Splitting on any nonconstant coordinate proves the bound by induction. For $n=0,\ldots,15$ the values are
$$0,0,1,2,4,5,7,9,12,13,15,17,20,22,25,28.$$
In a six-cube a cut of smaller side $r\le32$ costs at least $p(r)=6r-2E(r)$. For $r\le10$ these values are $0,6,10,14,16,20,22,24,24,28,30$. For $11\le r\le32$ they are at least 32, by the same recurrence. For a disjoint union of four such six-cubes, boundary at most 31 therefore implies total smaller-side size at most 10. Indeed $p(r)\ge3r$ in the relevant range and the boundary is even. For total size $s\le10$ the cost is at least $p(s)$, by superadditivity of $E$.

A labelling with even parity on all squares of a cube is a vertex cut. Integrate the labels along a path from a fixed vertex, taking sums modulo two. Interchanges of successive distinct directions and cancellation of repeated directions preserve the sum, so it is path-independent. Odd labellings exist, for instance by using the sum of earlier coordinates modulo two on each direction.

## Three repairs

Assume $L\le32$. Choose a minimizing repaired horizontal labelling $R_i$ for each of the three axes. On the six directions avoiding $i,j$, the two repairs differ by a cut on each of four six-cubes. Use the smaller sides of these cuts as a set of physical vertices $P_{ij}$. If all $d_i,d_j,d_k$ are positive, all three differences have size at most 31, so each pivot set has size at most 10. We handle zero distances below.

The symmetric difference of all three pivot sets has vanishing boundary in the five common directions (those outside the three axes), since the edge discrepancies cancel. Its size is at most 30, smaller than one five-cube. It must be empty. A vertex in any pivot thus belongs to exactly two, and we color it by their shared index. The three color classes $F_i,F_j,F_k$ are disjoint, $P_{ij}=F_i\cup F_j$, and their union $F$ has size $s\le15$.

Toggle $R_i$ by the boundary of $F_i$ on its horizontal edges, and do the same with the other two repairs. Because the pivot boundaries are precisely the pair discrepancies, the three adjusted labellings agree on all overlaps. Together they specify a full odd labelling $H$. Every square belongs to at least one of the three horizontal systems, and vertex cuts preserve square parity.

## Four gauges

Write $E_5$ for the number of edges internal to $F$ in the five common directions, $E_8$ for all internal edges. Average the edit distances from $G$ of the four full odd labellings $H$ and $H\triangle\partial F_a$ for each of the three colors $a$. Denote the mean by $h\ge\tau$.

For one edge, let $t$ be the number of the three cuts $\partial F_a$ containing it. Then $t$ is 0, 1 or 2. Its mean edit contribution is $t/4$ if $H$ agrees with $G$ there, and $1-t/4$ otherwise. A common edge contributes $t$ or $3-t$ to $L$, respectively. Thus its contribution to $L-2h$ is at least $1/2$ if it has just one endpoint in $F$, and at least zero otherwise. An edge along distinguished axis $a$ is tested by only two repairs. Put $t'=t-\mathbf1_{\partial F_a}$. Its contribution to $L$ is $t'$ or $2-t'$. Its contribution to $L-2h$ is consequently at least $-1/2$ per colored endpoint. Counting endpoints gives
$$ L-2\tau\ \ge\ L-2h\ \ge\ (5s-2E_5)/2-3s/2=s-E_5.$$

An independent lower bound is $L\ge7s-2E_8$. At each colored site count seven incident directions, excluding its own color axis. An edge leading outside $F$ among these is tested by at least two repairs with opposite answers. Deducting twice the total number of internal edges accounts for all incidences omitted from this argument.

## Excluding a short violation

Suppose $L<2\tau$. Then $E_5>s$, so $s\ge6$. The bound $L\ge7s-2E(s)$ excludes $s=9,\ldots,15$. For $s=6,7$, the induced graph on common directions is connected, since the largest possible internal count upon splitting $s$ into two nonadjacent parts is at most $s$ by the table. Hence all vertices share the same three distinguished bits, and $E_8=E_5$. For $s=8$, necessarily $E_8=12$ or $7s-2E_8>32$. Any eight vertices inducing 12 edges form a three-cube. Indeed splitting on any varying coordinate needs two groups of four with four internal edges each and full overlap across the split, by the recurrence. Four sites with four edges form a square. As $E_5>8$, all three varying axes must be common, giving $E_5=E_8$ again.

For $s=7,8$, let $e$ count internal edges with unlike colors. These contribute at least one edit each, so $L\ge7s-2E_8+e$. With multiple colors, $E_8-e\le E(s-1)$ by checking the two-part splits in the table. Thus $L\ge7s-E(s)-E(s-1)>32$. With one color, each of its two incident pivot cuts has cost at least 24. The other two horizontal repairs agree with $H$ on all edges they test, and together cover every edge. Their distances therefore sum to at least $\tau$. Hence $2L\ge48+\tau>48+L/2$, impossible.

For $s=6$ we have $E_5=E_8=7$. As $L-2\tau\ge-1$, violation requires $L=2\tau-1$. The four gauges are all shortest and every edge attains its lower bound. Each of the six colored sites has exactly two distinguished edges edited by $H$ (the two nonowner axes). Every internal edge with different colors is edited and no other internal edge is. These assertions follow directly from the individual prices above. Let $e$ count different-color internal edges and $K$ count common edges edited by $H$ from $F$ to its exterior. The three changes of distance from toggling the color classes are zero. Summing them yields
$$0=8s-2(7-e)-2(12+2e+K).$$
Indeed the first two terms count total cut lengths and the last subtracts twice the edits on the cuts. Thus $e+K=5$. It follows that $\tau\ge12+e+K=17$, implying $L\ge33$.

## Zero costs

If two distances are zero, only squares on those two axes might fail parity. Their parity is constant across the other six axes because the six parities on a three-cube sum to zero. A failure would require the third repair to fix all 64 edge-disjoint squares, impossible. Thus $\tau=0$.

Suppose $d_i=0$ and $d_j,d_k>0$. Then $|P_{ij}|,|P_{ik}|\le10$. Gauge $R_j,R_k$ by those respective pivots to agree with $R_i=G$ wherever $R_i$ is defined and they are defined. They could still disagree along $i$. The discrepancy along $i$ is constant across sites differing in any common direction, by oddness of the corresponding squares. Its four values on the bits $j,k$ sum to zero modulo two. Indeed write $\partial_a f$ for the difference modulo two across direction $a$, and use $g_a$ for the original labels in direction $a$. If $u,v$ denote the adjusted $i$ columns of $R_j,R_k$ then
$$\partial_k u=1+\partial_i g_k,\qquad \partial_j v=1+\partial_i g_j,$$
so $\partial_j\partial_k(u+v)=\partial_i(\partial_j g_k+\partial_k g_j)=\partial_i1=0$.
A nonzero discrepancy would cost at least $2\cdot32=64$, whereas its size is at most $L+|P_{ij}|+|P_{ik}|\le52$. Hence the adjusted repairs define a full odd labelling differing only along $i$. Its distance is at most $d_j-p(|P_{ij}|)+|P_{ij}|\le d_j$ since the original common-direction discrepancy from $G$ costs at least $p(|P_{ij}|)$. Likewise it is at most $d_k$, proving $2\tau\le L$.

## Sharpness

The square-free 665-edge graph in witness.json has $\tau=17$ and $d_5=d_6=d_7=11$. It is obtained by deleting 17 edges of a 682-edge odd labelling. Each upper bound has explicit repair positions and each matching lower bound has that many pairwise edge-disjoint even squares. Thus the proposed threshold cannot be raised to 34, even for a square-free input. This does not show sharpness on graphs with 683 edges.

Run python -B witness.py to regenerate the JSON from spin.txt using Python 3.10 or later. In the sparse encoding bit $8x+a$ is the edge from $x$ along axis $a$, with $x_a=0$. The initial odd labelling is prefix parity toggled at the vertices marked by the 256-character spin string. The optional discovery program up.cpp used mt19937 seed 7888 and 0.625 CPU seconds. No optimization program is needed for verification.

Use python -B verify.py to check the stored example and all four certificates with an independent diagonal-based face generator. Run lean -j1 Gauge78.lean for the local price, induced-edge table and numerical deductions in the short violation argument. This Lean module takes geometric counting hypotheses as inputs and does not formalize the entire proof. The two runs took 0.064 and 2.00 CPU seconds, respectively.
