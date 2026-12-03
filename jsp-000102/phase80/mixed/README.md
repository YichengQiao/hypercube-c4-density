# A mixed pair of cost ten

Suppose a square-free 683-edge graph has one even-sized column h. The cost vector **10 on h, 10 on an odd column j and 11 on the six others** is impossible. This covers profiles A and B. The proof uses the earlier full repair distance of at least 15, the [31-edit reduction](../roles/) and two short finite checks.

Fix one minimizing horizontal repair R_a for each cut. It makes the seven horizontal counts all of the same parity. On the six axes shared by a pair their discrepancy is the boundary of a vertex set P, chosen smaller on each six-cube. All these sets have size at most seven by the small-cut inequality. On every triple the three sets sum to zero modulo two. The size parity of P equals the difference modulo two in the repaired column parities (count transitions along any one common axis). Here the repaired parities are odd for h and the six high-cost axes, even for j. In a triple with cost 31 the union of its three pivots is constant in each of the three distinguished coordinates by the 31-edit reduction. This statement covers all profiles with the indicated finite hypotheses. Applying it to h,j and each third axis shows P_hj consists of only one site x, by odd parity.

For any triple the gauge construction gives full odd extensions H_a of R_a whose pair differences on **all** directions are the cuts of their pivots. Indeed these are the base labelling switched on the individual colors. Consequently the full cost is at most $d_a+T_{ba}+|P_{ab}|$, where T counts edits of the indicated repair on the second axis. For the pair h,j this implies $T_{hj},T_{jh}\ge4$. The six odd columns distinct from j each cost at least one in R_j. Thus $T_{jh}=4$ and each of the six costs one. They cost zero or two each in R_h, by the singleton pivot. At least three are zero since $T_{hj}\ge4$.

Each zero forces the corresponding singleton edit of R_j to touch x. Four such incidences would improve this seven-dimensional repair by switching x. Thus there are exactly three, all remaining costs are two, and $T_{hj}=4$. R_j has no other horizontal edits at x. Both full extensions have cost exactly 15. In particular H_j adds five edits in column j, one at x (the cut toggles a position outside the four edits of R_h). Although extensions were built separately on each triple, H_j is the same on all edges, since its j column always comes from R_h by switching x.

Translate x to zero. Label the zero axes 0,1,2 and the other high-cost axes 3,4,5. Put h=6 and j=7. The edit set W of H_j has four edits at zero (0,1,2,7), four more in axis 7, four in axis 6, and one away from zero on each axis 3,4,5.

For each zero axis k the pivot P_hk has at least four sites by $15\le11+0+|P_{hk}|$. Its size is even and its six-direction boundary is at most 21. The table excludes six or more, so it has size four. Thus S=P_jk is a triple omitting zero or a five-set containing zero. Its bits h,j,k all vanish, since the union contains zero and does not vary in these directions. The repair R_k on the k-horizontal edges is H_j toggled by the cut of S. Its saving over the projected W is $14-11=3$. If e counts links inside S and a counts W on its horizontal boundary, then $2a+2e=3+7|S|$.

## Triples

For a triple $a=12-e$. The zero-axis singleton edits contribute at most the number q of neighbors of zero in S along axes 0,1,2. The three other horizontal singleton edits contribute at most three. Therefore $u=9-e-q$ edits are required on axes 6,7 from S. There are only eight beyond zero. At most two can be supplied per site. Hence $e+q\ge3$, and since $e,q\le2$, $u\ge5$. Each site must supply at least one edit on axes 6,7. In particular such an edit occurs at a zero-axis neighbor.

If all three k have triples, [test.py](test.py) loops through the 49 possible triples for each k. For any two, their required counts sum to at most 8 plus twice the intersection size. Across all three the sum is at most twice the sum of the four largest site frequencies. Indeed eight edits of capacity two per site maximize incidence by filling the four most frequent sites. The three lists have no compatible choice.

## Five sites

Here $a+e=19$. As $a\le14$ and $e\le5$, every horizontal edit crosses the boundary and e=5. In particular every site supplies a 7 edit, all four nonzero sites supply a 6 edit, and S cannot include a zero-axis neighbor (the k bit is fixed, and the other two singleton edits cross the boundary). No triple can coexist with this case. If there are three such five-sets, they all coincide by the 7 edits. Thus all three zero bits vanish throughout S.

[five.py](five.py) takes all five-sets containing zero with five links in the resulting three-cube of axes 3,4,5. It places their three remaining singleton edits on exits from nonzero sites. This leaves 27 explicit supports. The physical programs from [phase 79](../../phase79/lights/NEXT.md) reject all 3,474 filtered assignments of additions and deletions after 4,380 nodes. The prior empty-square and four-cover facts are used. The native enumeration and geometric proof in this file are outside Lean.

Run `python3 -B replay.py` here on Linux with g++ supporting C++20.
