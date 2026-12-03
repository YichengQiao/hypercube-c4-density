# Every cut needs three horizontal deletions

**Proposition.** For any square-free 683-edge subgraph of the eight-cube and any cut along one axis, every repair to two odd horizontal shores removes at least three selected edges. Additions are unrestricted. Equivalently, in the horizontal selected subgraph one must remove at least three edges before it can be included in a pair of odd shores. This holds for all direction profiles. The proposition is a paper proof. Four independently replayable SAT refutations also check the last arrangement. This supplement has no new Lean theorem.

Use the definitions and results of [Small repairs](../construct/SMALL-REPAIRS.md). It remains to rule out $r=2$ with $a=2,3$. In the repaired graph $K$, with primes denoting its fold, we have
$$7Q+Q'+12o=40-24a+12f,\qquad f\le a.$$
Each removed edge $e$ has $2+u_e+n_e+\sum_{v\in e}(d_v-5)$ blockers. Here $u_e$ counts its endpoints outside the crossing set $T$, $n_e$ counts transverse directions with neither incident horizontal edge in $K$, and $d$ is actual degree in $K$. Each blocker must contain one of the additions, each addition in at most one blocker of $e$. Thus
$$\sum_{v\in e}\max(0,5-d_v)\ \ge\ 2+u_e+n_e-a.$$
If the removals meet then $n_1+n_2\ge1$. Let $t$ count removals with both endpoints in $T$. Each of these gives an opposite pair counted by $o$ unless the opposite edge across the cut is added. Distinct such exceptions use distinct additions and give no full square. Hence $o\ge t-(a-f)$.

## Equality in the budget

For three additions the budget forces $f=3,Q=o=0$, so $t=0$. Both removals have $u_e=1,n_e=0$ and three blockers using all three additions. They are disjoint. The additions all have both endpoints in $T$.

For two additions $f\ge1$. If $f=1$, then $Q=o=0$ and $t\le1$. At least one removal requires a deficit, impossible. Hence $f=2$ and $7Q+Q'+12o=16$. If $t=1$ the other removal requires a deficit, and if $t=2$ the opposite pairs alone exceed the budget. So $t=0$ and $Q\le2$. Disjoint removals require at least two units of deficit. Incident ones require at least three with multiplicity, so the only way to pay is a unit deficit at the shared vertex and one at a tip. In either case $Q=Q'=2,o=0$ and all deficit bounds are tight. In particular $u_e=1$ for each removal, every endpoint has degree at most five, and both additions, with both endpoints in $T$, block both removals.

If the removals meet, each addition must touch the common vertex, as proved for one addition in Small repairs. The shared position is in $T$. Its degree sum across both shores is at most $4+6$ and decreases by four under the fold, since both full squares and no vertical-only opposite pair meet there. Degree sum at most six costs at least six units of folded charge. This is impossible.

## Disjoint removals

In either case all edges are in a single shore, since a horizontal blocker lies entirely in the shore of its removal. Each addition meets the $T$ endpoint of a removal or is its parallel translate by one transverse step. With parallel removals an addition meeting both endpoints over $T$ would be in their shared square, which supplies no blocker. Therefore all additions are parallel translates. There are at most two common translates, at the two intermediate vertices of a distance-two pair in the transverse cube. If both are additions, then all four sides of that transverse square are selected at either endpoint level, because both translates block both removals. This violates odd parity in $K$.

For nonparallel removals an addition must join the two $T$ endpoints, or be parallel to one removal and meet the $T$ endpoint of the other. Each of these three possibilities gives at most one edge. A joining addition, if used, shares a blocker with either of the parallel choices for one of the removals. Hence only two additions are possible, one parallel to each removal. The two $T$ endpoints must be neighbors. Indeed otherwise each is a neighbor of the other removal's $U$ endpoint, so their displacement uses both removal directions and the two $U$ endpoints coincide.

Number the three-cube in binary with directions of weights $1,2,4$. The lower-shore removals are $01,46$ and the additions $02,45$, with $0,2,4,5\in T$ and $1,6\in U$. The blockers and odd parity force every lower edge in this three-cube except $01,46,37$ selected. At either position $0,4$ the degree sum is at most $5+6$ and drops by two. Each therefore uses a unit of folded charge. Necessarily their original degrees are $5,6$ (lower, upper), folded degrees $4,5$ in either order. The original deficient vertices are the lower copies of $1,6$. At $2,5$ the degrees necessarily change from $6,6$ to $5,5$. All unmentioned degrees are five or six.

## Four arms

Work at $01$. Let $c$ be the upper bit on $01$, $y$ the upper bit on $13$, $s$ the crossing bit at 3 and $4+a_0$ the folded lower degree at 0. The upper bits on $02,04,45,15$ are $1,0,1,c$, respectively. For each of the four directions outside the three-cube use the same eight-component vector as in the [five-arm lemma](../construct/SMALL-REPAIRS.md),
$$(X,1-X,B,C,X\oplus u,(1-X)\oplus(1-v),B\oplus u,C\oplus(1-v)).$$
Here $X,1-X$ are lower selection bits at $0,1$, $B,C$ the upper bits and $u,v$ the displaced crossing bits. The lower arms are complementary because $n_e=0$ and both blockers are already accounted for. If $u=1$ then $B\ne X$. If also $v=1$, then $B\oplus C\oplus c=0$ by odd parity and disagreement at the displaced edge. Subtracting the three internal edges and the crossing from the degree bounds gives component sums at least
$$(2,2,4-c,5-y-2c,3+a_0,4-s,3-a_0-c,5-y'-2c),$$
where $y'=y$ for $s=1$ and $1-y$ otherwise. Components 1, 2, 3, 5 and 7 are exact.

If $c=0$, the fourth and eighth bounds require $y=y'=1$ and all four upper arms at 1 selected before and after folding. This forces all $v=1$, leaving only two selected lower arms at 1 after folding. Thus $c=1$. Apply the same one-arm weights $(0,0,1,1,1,1,-1,1)$ with maximum three. This gives $14+2a_0-y-s-y'\le12$, forcing $a_0=0$, $s=y=1$.

Exactly one of the four $u$ bits is one. Indeed the lower arm count at 0 increases from two to three, so the alternatives are one or three. In the latter case both initially absent arms have $u=1$. On those with $v=1$ we obtain $B=1,C=0$. The folded lower arm count at 1 is at least three, so more $v=1$ occur on $X=0$ than on $X=1$. But the upper counts before and after sum to at least four, so among $v=1$ at least half have $C=1$. Contradiction. The same conclusions hold at $46$ by symmetry (exchange the first two axes and flip the third).

## Signed degree identity

In either odd shore write $h(x)$ for horizontal degree and assign edge sign $+1$ for selected and $-1$ otherwise. The signed adjacency matrix $M$ satisfies $M^2=7I$ by cancellation of the two paths across each odd square. Hence
$$\sum_{y\sim x}M_{xy}(2h(y)-7)=7.$$
Use this also on the folded shore, which is odd.

At lower 0 before folding, two exterior arms are selected and both lead to positions in $U$. Each of these two neighbors lacks its translated $01$ by complementary arms and odd parity. At least one also lacks the direction of the other arm, to avoid a full square. Their horizontal degree sum is therefore at most eleven. The selected terms in the signed identity sum to at most $3+1+5+3=12$, using degrees at 2 and 4. The missing terms before negation sum to at least $1+1+3=5$, from position 1 and the two other exterior neighbors over $T,U$. Equality forces the two selected exterior neighbors to omit only the translated $01$ and one mutual direction between them. In particular both translated $04$ edges are selected. Thus the two selected exterior directions at 4 are exactly the complementary pair.

Name the exterior directions $A,B,C,D$ with $A,B$ selected at lower 0 and $C,D$ at lower 4. Relabel so $C$ is the unique exterior displacement from 0 into $T$ and $A$ the unique one from 4 into $T$. At folded lower 0 the selected arms are precisely $A,B,C$. Their terms sum to at most $5+5+3=13$. The missing terms sum to at least $3+1-1+3=6$, using the folded degrees at $1,2,4$ and the displacement $D$. Equality forces horizontal degrees $6,6,5$ at the three selected neighbors and degree five at lower 1.

Neighbor $B$ now lacks its translated $04$ because both ends are over $U$. This exhausts its absences. To avoid a full square, neighbor $A$ must lack direction $B$, exhausting its absences. Neighbor $C$ must therefore lack directions $A$ and $B$, exhausting its two absences. Thus all three translated $01$ edges are selected in the fold. They were absent in $K$, so their endpoints have equal crossing bits. Consequently the $v$ bits on $A,B,C$ are $0,0,1$. The folded lower arm count at 1 is exactly three, forcing $v_D=0$. On direction $C$ the upper arm at 1 is absent since $X=0,u=v=c=1$. On the other three directions the upper arms at 1 toggle. Their total count before and after folding is therefore three, contradicting the lower bound of two in each graph.

## Independent check of the final arrangement

Run `python3 -B check.py` from this directory. The Python standard library suffices. The generator [nonparallel.py](nonparallel.py) uses 128 crossing bits and 448 horizontal bits for each of the two shores before and after folding. It specifies the removals, both full squares, the lower arms of the blockers and complementarity on the other four arms. It imposes horizontal oddness, the fold XOR rule, disagreement on every other slot inside $T$, and the degree restrictions from the end of Disjoint removals. Each parity rule forbids all bit patterns of the other parity. Each degree bound forbids all subsets of bits that exceed it or of zeros that violate it. The two folded degree orders at each of 0 and 4 give the four instances. Each has 1920 variables and 69748 clauses. The two last sections of the paper proof are unnecessary for this check.

The four proofs have 182, 267, 90, 93 additions. [pilot.json](pilot.json) records Glucose4 discovery (0.16 CPU seconds total) and [proofs.json](proofs.json) records formula and proof hashes and independent reverse-unit-propagation checks (0.94 CPU seconds). The solver is required only to repeat discovery. The checker ignores deletions. Its last accepted addition is the empty clause.
