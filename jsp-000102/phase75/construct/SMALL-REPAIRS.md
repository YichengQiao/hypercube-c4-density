# Small repairs of horizontal parity

Call the two copies of $Q_7$ perpendicular to a fixed axis the horizontal shores. A repair toggles any horizontal edges to make every horizontal square odd. It may create full vertical squares. Write $r$ for the number of originally selected edges removed and $a$ for the number of originally missing edges added. All assertions below pertain to a square-free graph of size 683. They use the [folding identity](README.md). They are mathematical arguments, with a kernel-checked five-arm inequality at the last step.

**Consequences.** For every cut, $r\ge2$ and $a\le 2r-1$. If the eight directional parities split one even to seven odd, the minimum combined repair length is at least four on the even direction and at least five on each odd direction. In particular this holds for A and B. Combining this with the small-syndrome results proved below gives at least 16 even squares omitting the even direction and at least 18 omitting each odd direction. No restriction on the pair of original shores or on a seed library is needed.

## Counting a repaired graph

Write $T$ for the selected crossing positions and $U$ for their complement. For the repaired graph $K$, write $f$ for the number of full vertical squares and $o$ for the number of vertical squares whose only selected edges are the two crossings. Thus $f\le a$ and the total size is $683+a-r$. Both shores of $K$ have only odd squares. Put $q(d)=(d-5)(d-6)/2$ and write $Q,Q'$ for the total charges in $K$ and its fold. The identity gives

$$7Q+Q'+12o=24(r-a)+12f-8.$$

This proves $a\le 2r-1$. In particular, one cannot complete both shores by additions alone. A single deletion alone would put all six even horizontal squares on that originally selected edge. Thus there would be no horizontal empty square and at most six horizontal adjacent pairs. This violates the folding bound $8Z_h+Y_h\ge8$. If $r=a=1$ then $Q=0$ and $f=1$. Every horizontal degree in $K$ is at least 4. For the removed edge, at least $4+4-6=2$ transverse directions have both incident edges present in $K$. Odd parity supplies the parallel edge in each such square. Call these three selected edges a blocker. Reinstating the removed edge in the original graph destroys at most one blocker through the one added edge. Thus $r\ge2$.

## Repairs by deletions alone

We exclude $r=2$ in any direction profile, and $r=3$ when the removed edges use at most two different directions. Refer now to the **original** graph, writing $Q_0,Q'_0$ for its charge and that of its fold. Every even horizontal square contains exactly one removed edge. Indeed an even square must contain an odd number of deletions and cannot already contain three selected edges. Therefore $Z_h=0$ and $D_h\le6r$. Each horizontal square shared by two removed edges is odd and costs two of these $6r$ incidences. No square contains three removed edges.

Call an even horizontal square successful if it becomes empty or full under the fold. With $N$ successes and $o_0$ the original count of vertical-only opposite pairs,

$$N-Q'_0\ \ge\ 8+7Q_0+7O_h+12o_0.$$

This is the folding identity with the nonpositive transformed horizontal opposite-pair term discarded. We have $o_0=0$ and $Q_0+O_h\le1$. Assign each success to its unique removed edge. An edge that flips under the fold turns its $k$ successes into empty squares. Each endpoint then has degree at most $7-k$. At either endpoint the new charge is at least $\max(0,k-2)$. Distinct endpoints can be chosen for all flipped edges because any set of at most three distinct cube edges has at least as many vertices as edges.

An edge that does not flip has one endpoint in $U$ and one in $T$. If neither endpoint has degree below five, their total horizontal degree is at least nine. This exceeds the baseline $2+6=8$ obtained by allowing one incident transverse edge on each of the six squares through it. Thus some shared square has both incident transverse edges present. In that square the edge is the middle of a three-edge path and the other removed edge must be an incident transverse edge. A shared square between parallel removed edges cannot raise the baseline. There is at most one shared square with a nonparallel removed pair. For three edges in two directions, an edge meeting both parallel ones would put all three in a single square.

If $Q_0=1$, at most one vertex has degree below five. At least 15 successes are needed, so $r=3$ and at most one square is shared. At most two removed edges can fail to flip. Indeed, if two meet the low-degree vertex, their shared square uses up the only available shared square. If at most one meets it, at most one other can be the middle of a path as above. Two unflipped edges and a flipped one contribute at most $6+6+2=14$ after subtracting charge. Fewer unflipped edges only lower this bound.

If $Q_0=0$, at most one edge fails to flip. When all flip, the net count is at most $2r\le6$. Otherwise let the unflipped edge $e$ share the exceptional square with the flipped edge $p$. Both endpoints of $p$ belong to $T$. If both belonged to $U$, they would require horizontal degree sum at least ten, while only one nonparallel shared square is available. At the common $T$ endpoint, $k$ successes of $e$ force degree at least $2+k$ after folding, because the crossing, $e$, and $k$ transverse edges are present. The $l$ successes of $p$ force degree at most $7-l$. Thus $k+l\le5$. Even with a third flipped edge the net count is at most seven. This contradicts the required eight.

## Two deletions and one addition

Return to the repaired graph $K$. Call the removed edges $e_1,e_2$ and the added one $b$. An endpoint with actual degree $d$ in $K$ has deficit $\delta=\max(0,5-d)$, costing at least $\delta(\delta+1)/2$. For removed edge $e$, let $u_e$ count its endpoints over $U$ and $n_e$ the transverse directions with neither incident edge selected. Its number of blockers is the sum of its horizontal endpoint degrees minus six plus $n_e$. Hence

$$\sum_{x\in e}\delta_x\ \ge\ 1+u_e+n_e,$$

since a single addition can destroy at most one blocker when returning to the original graph. Equality requires one blocker and $b$ in it. If the removed edges meet, their shared square in $K$ has just one of the two remaining edges. Thus $\sum n_e\ge1$.

Let $t$ count removed edges with both endpoints over $T$. Their projections are distinct because the original graph is square-free. Each gives a vertical-only opposite pair in $K$, unless its opposite is the added edge. That exception implies $f=0$. Consequently $7Q+Q'\le28-12t$. For $t=2$ the budget allows no deficit. For $t=1$ it allows $Q\le2$. Disjoint edges would demand at least three units of deficit. Incident edges demand at least four units with multiplicity, whereas a budget of two can pay at most three. Hence $t=0$ and $Q\le4$.

For incident edges the deficit demand is at least five. The only way to pay with $Q\le4$ is a deficit of two at the shared vertex and one at a tip. This spends four and gives equality in both blocker bounds. We have $f=1$, $o=0$, $Q'=0$. The addition $b$ must block both edges, outside their shared square. It must meet their shared vertex. Indeed a parallel translate of either edge meeting the other would be in the shared square, and the two distinct tips are at distance two. Thus the deficient shared vertex lies over $T$ on the unique full square. At a $T$ position the sum of the two actual degrees changes under folding by twice the number of incident vertical-only opposite pairs minus twice the number of incident full vertical squares. At this position the original sum in $K$ is at most $3+6$ and decreases by two, contradicting $Q'=0$.

For disjoint edges we need four deficit units. Equality forces all four endpoints to have degree four in $K$. Each removed edge has one endpoint in $U$ and one in $T$, exactly one blocker containing $b$, and $n_e=0$. Again $f=1$, $o=Q'=0$. The addition cannot meet a deficient endpoint because its position is in $T$ and then the degree sum, at most $4+6$, would decrease by two. So $b$ is parallel to both removed edges and one transverse step from each, all in one shore. This gives the two possible configurations tested in [parallel.py](parallel.py). The following argument only needs one of the two removed edges.

## Five-arm inequality

Number four positions of the corresponding square $0,1,2,3$, with $b=01$ and the removed edge $23$. Positions $0,1,2$ belong to $T$ and position $3$ to $U$. In order $01,02,23,13$, the lower and upper shores in $K$ have bits $(1,1,0,1)$ and $(1,0,c,c)$ for a bit $c$. Indeed $01$ gives the only full vertical square, all other edges within $T$ disagree, and both shores are odd. Over positions $0,1$ the two degrees must each be six in $K$, and five in the fold. At position $2$ the degrees are four and six, then five and five. The paired degree sum here does not change. At position $3$ the lower degree is four and the upper is five or six. After folding both are five or six.

In any one of the five remaining directions, write the lower arms at $2,3$ as $X,1-X$ (no additional blocker and no direction counted by $n_e$), the upper arms as $B,C$ and the join statuses at the displaced positions as $u,v$. If $u=1$ then $X\ne B$. If $u=v=1$ then $B\oplus C\oplus c=0$ by odd horizontal parity and disagreement on the displaced edge. The arm contributions to lower, upper, folded lower and folded upper degrees at $2,3$ are

$$(X,1-X,B,C,X\oplus u,(1-X)\oplus(1-v),B\oplus u,C\oplus(1-v)).$$

The lower bounds on their sums are $(2,3,5-c,5-2c,4,4,3-c,5-2c)$. Positions 2 and 7 of this vector, counted from 1, have exact totals. For $c=0$ use weights $(0,-1,0,1,0,1,0,1)$, of maximum price two per arm and required total at least eleven. For $c=1$ use $(0,0,1,1,1,1,-1,1)$, of maximum three per arm and required total at least sixteen. Both are impossible. The one-arm maxima follow by checking the 32 binary assignments at each bit. The [Lean theorem](Arm75.lean) is `Arm75.impossible_of_counts`. It assumes the two arm rules and the indicated degree bounds. The reduction from a physical graph to those hypotheses above is a paper proof.

## Direction parities and weight

In a seven-cube with odd squares, all direction counts have identical parity. Sum modulo two over the 32 squares in any direction pair. The same is therefore true of the sum of two odd shores. When the cut omits the unique even direction, the repair must toggle either zero or seven column parities. This forbids three switches. When it omits an odd direction, it must toggle exactly one or six. This forbids four switches and forces a three-switch repair to use at most two directions. The only three-switch cases left by $a\le2r-1$ were excluded above.

Here is a self-contained version of the weight bound. Mark the even squares (the syndrome). On every three-cube the number of marks is even, since each edge occurs twice. If marked squares pairwise intersect, they have a common vertex by coordinate consistency. At this vertex the marked direction pairs form a complete bipartite graph across a partition of the directions. Indeed every triple induces even parity, so the labels of all pairs are the XOR of their labels with a fixed reference direction. Toggling the incident edges of the smaller part repairs the syndrome, of weight $k(n-k)$ for part size $k$ in dimension $n$.

Otherwise some direction separates two marked squares and both horizontal subsyndromes are positive. Inductively a positive syndrome in dimension $n\ge3$ has weight at least $n-1$ (base $n=3$ by parity). In dimension $n\ge4$ either it has a one-edge repair and weight $n-1$, or it has weight at least $2(n-2)$ by the two positive sides or the bipartite formula. In dimension $n\ge5$ equality at $2(n-2)$ admits a two-edge repair. In the separated case both sides have singleton repairs, no vertical square is marked, and the two markings agree by three-cube parity. Copy either repair to both sides.

Now in dimension seven with total weight at most 16 the common-vertex case requires at most three switches. In the separated case let side weights be $a\le b$ and let $V$ be the vertical marks regarded as edges of the six-cube. On each six-cube square the parity of $V$ is the XOR of the two marks by three-cube parity. Thus a repair $A$ on the first shore and $A\triangle V$ on the other is a repair of the whole graph. Alternatively, choosing respective shore repairs $A,B$ leaves the vertical residual $A\triangle B\triangle V$ even on every six-cube square. This is a cut, by path independence (interchange consecutive distinct coordinate steps and cancel consecutive equal ones). Toggling the crossing edges over the smaller side of the cut completes the repair.

A cut of size at most eight in dimension six has smaller side of size at most one. Indeed the boundary of $s$ points in an $n$-cube is at least $s(n-\log_2 s)$. Split the points into two layers of proportions $p,1-p$, with $p\le1/2$. Induction gives the bound since there are at least $s(1-2p)$ crossing boundary edges and binary entropy is at least $2p$ by concavity. Empty parts contribute zero. At $n=6$ the bound on $2\le s\le32$ is at least ten by concavity. A nonzero singleton cut has size six.

* For $a=b=5$ take singleton repairs. The residual has size at most $2+6=8$, so the repair costs at most three.
* For $a=5,b=8$ take repairs of sizes one and two. The residual has size at most $3+3=6$, so the repair costs at most four. At total weight at most 14 the residual has size at most four and is empty.
* For $a=5,b\ge9$ we have $|V|\le2$ and the copied repair costs at most four. Total weight at most 14 would force $V$ empty and $b=a$, impossible.
* Otherwise $a=b=8$ with $V$ empty. Copy a two-edge repair.

In dimension seven the syndrome has even weight by counting the six incidences of each edge and using the even number of squares. Thus weights up to 14 and 16 cost at most three and four respectively. With both shores nonzero and combined weight at most sixteen only $6+6$ and $6+10$ occur, requiring at most three switches combined. This gives the stated horizontal weight bounds.
