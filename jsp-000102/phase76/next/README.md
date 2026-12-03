# Parity sectors of a repair

Along an arbitrary axis $k$, let $K$ have odd squares on each horizontal seven-cube. Its crossing set $T$ is arbitrary. Put $h=|T|$, $q(d)=(d-5)(d-6)/2$ and use primes for the phase 75 fold along $k$. On shore $s$ let $m_s,m'_s$ count horizontal edges, $Q_{s,b},Q'_{s,b}$ sum the charges of the actual eight-dimensional degrees on parity $b$. The label in Lean is the parity of all eight bits. Within a shore this is a bipartition.

## Kernel-checked identities

`Sectors76.identity` proves
$$2(Q_{s,b}+Q'_{s,1-b})+3(m_s+m'_s+h)=2048.$$
Thus the two paired sectors have equal charges, each at least one and congruent to one modulo three. In particular $Q_s+Q'_s\ge2$ and $Q_s+Q'_s\equiv2\pmod6$. See `Sectors76.bounds` and `Sectors76.entire`. The crossing count is computed from the chosen shore. The horizontal count sums horizontal degrees on one bipartition class, counting each edge once.

Geometrically the chosen shore, its fold on the opposite side, and the unchanged crossings form an all-odd eight-cube. This gives another interpretation of the identity. The Lean proof uses a pointwise formula. For horizontal degree $d_H$ let $U=d_H^2+(7-d_H)^2$ and let $C$ count horizontal directions whose selection bit agrees with the crossing bit at the vertex. Then $4q(d)+6d+3=U+2C$. On one parity class $\sum U=28\cdot64$ by `Field76.field` on the opposite parity class. The combined sum of $C$ on an original parity class and the opposite folded one is $7\cdot64$, since each slot contributes exactly once.

`Shortcut76.disjointImpossible` gives another proof for disjoint removals in the two-deletion problem, with a positive number of additions and both removals oriented at their selected-crossing endpoints. All repaired charge is in one shore by the earlier tight-budget reduction. The far folded shore must therefore spend at least two units. This immediately rules out one addition. For two additions there is no remaining folded charge on the near shore. But the first four-arm bound `Terminal276.info` forces a degree-four vertex there. The shortcut shares the physical reduction `Large76.physical`. It does not invoke `Terminal176.impossible` or `Terminal276.impossible`.

In a directory with the sources, set `LEAN_PATH` to include the output directory and compiled dependencies, then run

~~~sh
lean -o Sectors76.olean Sectors76.lean
lean Shortcut76.lean
~~~

`Sectors76` imports `Field76`. `Shortcut76` imports `Sectors76`, `Layer76` and `Large76`. See [sectors.json](sectors.json) for source hashes and single-module measurements with precompiled dependencies. All printed dependencies are standard axioms.

## Three deletions require at most four additions

**Paper proposition.** Suppose the original graph $G$ is square-free with at least 683 edges and a repair $K$ to two odd shores has $r=3$ removals and $a$ additions. Then $a\le4$. Moreover $Q+W>0$, where $Q$ is the repaired charge and $W$ counts removals having both endpoints over $T$ plus additions failing to have both endpoints over $T$. This proof of the three-deletion restrictions is separate from the Lean theorems above.

Let $Q'$ be the charge of the fold of $K$. By `Budget76.cost`,
$$12a+7Q+Q'+12W\le64.$$
Writing $Q+Q'=4+6p$ with $p\ge0$ gives $2a+Q+p+2W\le10$. In particular $a=5$ requires $Q=W=p=0$. We now rule out $Q=W=0$ throughout.

All additions have both endpoints over $T$. Each removal has at least one endpoint over the complement. Consider a removed edge $e$ in its own shore. A blocker consists of the other three edges of a square through $e$ when all three are selected in $K$. Write $u_e$ for the number of endpoints outside $T$ and $n_e$ for the count of transverse horizontal directions in which neither endpoint selects an arm. By oddness, both incident arms being selected suffices for a blocker. Counting arms gives
$$b_e=2+u_e+n_e+\sum_{v\in e}(d_K(v)-5)\ge3.$$
Choose a paying addition in each blocker, possible by original square-freeness. The payers for a given removal are distinct. With at most five additions any two removals share a payer and hence are in the same shore.

Suppose a removal has both endpoints outside $T$. It needs at least four payers, all parallel translates by one step. It shares at least two payers with any other removal. A nonparallel removal could use at most one such payer, since it must meet its sole possible $T$ endpoint. For a parallel removal, two common parallel translates would force both transverse paths between the removal positions selected in $K$ at either endpoint level. Indeed distinct positions with two common neighbors are opposite corners of a square. This violates oddness. Thus each removal has exactly one $T$ endpoint.

### Five additions

Each blocker has its incident arm at the $T$ endpoint selected before folding and absent after folding. The translated endpoint reached by that arm lies over $T$, whether its payer is the arm or the parallel translate. The removal itself remains absent after folding. Hence the folded degree at its $T$ endpoint is at most $7-b_e\le4$.

At $a=5$ each folded shore has charge exactly two. Thus no vertex can have degree less than four and all removals have exactly three blockers and $n_e=0$. Two incident removals would have $n_e+n_f\ge1$. Indeed in their common square one of the two remaining edges is missing by oddness. So the three charged vertices are distinct, all on the same shore. This costs at least three units, a contradiction.

### At most four additions, still with zero charge and zero waste

If two removals meet, they need at least seven blockers in total by the preceding common-square observation. Their shared vertex must have degree five, since degree six adds two to the demand. The two sets of payers share at least three edges. Each shared payer must meet the common vertex. Indeed their shared square supplies no blocker, a translate of one touching the other can only lie in that square, and the two tips are not neighbors. Thus the common vertex is over $T$. Its repaired horizontal degree is four, at least three of which come from additions. Toggle its horizontal star in $K$, preserving oddness. This reinstates at least two removals and loses at most one originally selected edge. The result contradicts `Sharp76.threeDeletions`.

So the three removals are disjoint. Each pair must share at least two payers. Parallel removals cannot do so, by the preceding transverse square argument (a payer joining their endpoints would be in their shared square). For nonparallel removals, a shared payer joins the $T$ endpoints or is parallel to one removal and meets the $T$ endpoint of the other. The joining payer cannot be used jointly with either parallel choice, as they pay the same blocker for one removal. Thus there must be one translate of each removal meeting the other's $T$ endpoint. Those endpoints must be neighbors. Otherwise each would be a neighbor of the other's outside endpoint, forcing displacement in the two removal directions and coincident outside endpoints. The three $T$ endpoints would form a triangle, impossible in a cube.

These restrictions do not establish that every repair requires four deletions. Cases with $a\le4$ and $Q+W>0$ remain outside the exclusion. No direction profile or density result from an external source is assumed.
