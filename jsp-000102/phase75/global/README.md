# Simultaneous strict Hall constraints in the eight-cube

Let $c_i$ denote the chosen edge count in direction $i$. The **site** of an edge is its endpoint whose $i$-bit is zero. Prescribe a favored parity $p_i$ of site Hamming weight independently for each direction. Write $f_i,o_i$ for the edge counts of favored and opposite parity, respectively. For a missing edge $e$, its blockers here are the **parallel selected edges** opposite $e$ in squares containing all three other edges. Write $N(U)$ for their union over the missing edges in $U$.

**Theorem.** Every realizable direction profile of a square-free eight-cube has a square-free realization satisfying all the following conditions at once.

1. $f_i\ge o_i$ for every direction.
2. If $c_i\ge64$, every nonempty set $U$ of missing favored edges in column $i$ has $|N(U)|>|U|$.
3. If $c_i\ge64$, the same holds for missing opposite edges whenever $|U|>f_i-o_i$.

Thus the criteria are valid for testing existence at any fixed labelled direction counts. They can change the graph, hole pattern, facet counts and even its isometry class. They should **not** be imposed when testing existence inside a fixed signed facet or a fixed syndrome unless coverage of that subproblem is established separately.

## Proof

Among all realizations of the labelled counts choose one minimizing $\sum_i o_i$. Translation by the vector of all ones except bit $i$ complements site parity in column $i$ and preserves it in every other column. Indeed, for column $j$ the site translation ignores bit $j$. The number of bits changed is seven if $j=i$ and six otherwise. This translation preserves every direction count and square-freeness. Hence $f_i\ge o_i$.

Consider a set $U$ of missing edges of one site parity in column $i$. Parallel edges in a coordinate square have opposite site parity. No two inserted edges can occur together on a square. It therefore suffices to delete $N(U)$ to insert all of $U$ safely. Suppose $|N(U)|\le|U|$. The opposite site parity has at least $c_i-(64-|U|)\ge |U|$ selected edges, so pad the deletion set to exactly $|U|$ within that parity. This preserves the entire count vector and all the other columns. For favored $U$ it decreases the objective by $|U|$. For opposite $U$ follow the exchange by the translation above. The new opposite count is $f_i-|U|$ and improves the objective if $|U|>f_i-o_i$. These contradictions prove the theorem. No extremal upper bound enters.

The same argument applies in every even dimension $n\ge2$ with threshold $2^{n-2}$. The favored strict Hall condition alone holds also in odd dimensions by the exchange argument. The [preceding reduction](../../phase74/Block74.lean) required at least two blocking squares for each individual favored missing edge at counts above 64. The stronger joint condition matters even when every column and both independent tests are active. The [586-edge control](counter.edges) has counts $(78,77,70,77,70,73,67,74)$, favored-even majorities and two or more blockers at every favored hole. In direction 7 its three holes at sites $0,3,6$ have only the three blockers $1,4,7$ between them. [Direct verification](counter.py) checks all 1,792 squares before and after exchanging the two triples.

## Forest and CNF

For the bipartite relation between favored holes and selected opposite blockers, strict Hall is equivalent to the following finite certificate. Each hole $u$ chooses a primary blocker $m(u)$ and a secondary blocker $w(u)$. The primaries are distinct. Nonnegative integer ranks on opposite sites satisfy
$$r(m(u))=r(w(u))+1.$$

To prove sufficiency, take any nonempty set of holes and the primary of least rank among them. Its secondary lies outside the set of primaries. For necessity, first take a matching saturating the holes, by Hall's marriage theorem. Draw arcs from each matched site to every other blocker of its hole. If any matched sites cannot reach an unmatched site, their holes form a nonempty set with exactly as many blockers as holes. Thus every primary reaches an unmatched site. Rank by shortest distance and choose the first step as secondary. Ranks are at most the total number of holes on the favored side. With majority they are at most $64-\lceil c_i/2\rceil$, hence at most 20 on the heavy and 21 on the light axes of profile A.

[forest.py](forest.py) starts from [the physical square and count encoding](../../phase56/decision-a/model.py). It adds favored-majority bounds and the forest for **condition 2**. Condition 3 is omitted from this CNF. The gates selecting primary or secondary imply absence of the hole and presence of all three other square edges. Active holes must select both kinds. There is at most one primary user of each opposite site. Multiple choices by one hole are harmless because one of each kind can be retained. Local rank words differ by one without overflow and agree with the ranks of the respective chosen sites. With no active hole the local rank words may be set to zero and one. The physical projection is exactly the majority and favored strict Hall subfamily. The theorem guarantees equisatisfiability for the unrestricted search at the given profile.

The matching test in [check.py](check.py) also identifies the largest tight set when ordinary Hall holds. It consists of the holes whose primaries cannot reach an unmatched site. Every tight set has this property by saturation of its entire neighborhood. With weak Hall on the opposite side, its largest tight set suffices to test condition 3. The test controls detect and report a deficient set separately. It would yield a strict improvement of a 682-edge graph without padding.

## Scope and replay

[Strict75.strongIff](Strict75.lean) proves the three-part equivalence on the original Full62.Graph with the exact physical square predicate and Physical66.direction. Strict75.existsIff gives the favored part alone. Neither theorem takes a coverage or extremal hypothesis. Both report propext, Classical.choice, Lean.ofReduceBool and Quot.sound. The native reflection includes parity and translation tables. Lean has no forest, DIMACS or solver correctness proof here. The [Lean receipt](lean.json) used precompiled phase-74 imports and took 2.83 CPU seconds, excluding earlier module builds.

~~~sh
python3 -B check.py
python3 -B counter.py
python3 -B forest.py --emit /tmp/forest75.cnf
python3 -B forest.py --probe
LEAN_PATH=/path/to/compiled/phase74/modules lean -j 1 Strict75.lean
~~~

Use Python 3.11+ and Lean 4.19.0. The forest checks use python-sat 1.9.dev25 and Glucose 4. The two physical checkers need only the standard library. The archived 682-edge controls are in [phase74/walk](../../phase74/walk/). The two A682 and D682 inputs give identical physical SHA-256 after orientation.

[The exhaustive test](checked.json) checks all 4,096 bipartite relations on three by four vertices against subset enumeration. Of these, 1,009 pass strict Hall. [The CNF tests](forest.json) agree on every relation and on existence for all 70 sorted four-cube profiles with columns from four through eight, for two preference patterns. They reject a six-cycle control, accept the exchanged graph, and check every CNF clause on two fixed 682-edge graphs with their own profiles. The CNF tests took 0.60 CPU seconds.

For $A=(88,85,85,85,85,85,85,85)$ the formula has 19,936 variables and 150,815 clauses. Its DIMACS size is 2,907,952 bytes and SHA-256 is `7891b2bb27651162c3f0bda1510b785cb7e22455278dcd48e1106fdbafabff57`. [The bounded probe](probe.json) returned UNKNOWN after 10,119 conflicts, using 0.33 CPU seconds including model generation. This gives no exclusion or new lower bound for 683. No improvement to the lower bound 44 on the largest heavy-column half count was obtained.
