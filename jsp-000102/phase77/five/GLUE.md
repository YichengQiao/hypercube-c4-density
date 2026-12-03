# Two distinct repairs would produce a short all-odd repair

**Proposition.** Let $G$ be a square-free 683-edge graph on $Q_8$. At most one of the eight cutting axes admits a repair of both horizontal shores to odd squares by removing three edges, with arbitrary additions and all crossings unchanged. By `Sharp76.threeDeletions` this means that at least seven axes require four or more removals for every such repair.

We give two ways to finish the proof. The first uses the [phase 35 distance theorem](../prior/35.md), asserting $|G\triangle H|\ge13$ for every all-odd $H$. The second uses the [phase 46 even-square floor](../prior/46.md), $D\ge53$. These are results of earlier mathematical arguments and computer-assisted exclusions. The first input avoids the subsequent computations needed to eliminate $D=47,49,51$. The two inputs share earlier dependencies. Neither is proved by the present Lean modules. Both routes use the fully formalized bound of four additions. Neither requires the stronger placement argument of [Four additions](FOUR.md).

## Common six-cubes

Suppose repairs exist for distinct cutting axes $i,j$. The repair for $i$ changes only $j$ and the six directions outside the pair, and symmetrically for $j$. By `Five77.fourAdditions` each uses at most seven edits. Write $a_i,a_j$ for the two addition counts, $A=a_i+a_j\le8$. The symmetric difference of their edit sets on the six common directions has size $\Delta\le 6+A$. On each of the four six-cubes obtained by fixing $i,j$, this difference is a cut. Indeed its edge bits sum to zero modulo two around every square. To recover vertex labels, sum these bits on a path from a fixed origin. Path sums do not change under interchange of consecutive unequal steps or cancellation of a backtrack. These operations reduce any path to a canonical ordered list, proving path independence. Taking the complement if necessary, use at most 32 vertices of each cube to specify its cut.

Let $\ell$ be the total number of these vertices. The following elementary bounds suffice.
$$
\begin{array}{c|rrrrr}
\ell&0&1&2&3&\ge4\\\hline
\Delta\text{ at least}&0&6&10&14&15
\end{array}
$$
In one cube, sets of sizes one, two and three have at most zero, one and two internal edges respectively. For $4\le s\le32$ the boundary size is at least $s(6-\log_2 s)\ge16$. For completeness, the internal edge bound $s\log_2(s)/2$ follows by induction on dimension. Split into sizes $u\le v$ with $s=u+v$, and count at most $u$ cross edges. The induction closes because the binary entropy of $u/s$ is at least $2u/s$ by concavity between zero and one half. Empty sets contribute zero. The minimum of the concave boundary estimate on $[4,32]$ is attained at an endpoint. The displayed truncated profile is subadditive (`Glue77.sumProfile`), so it applies to the sum over the four cubes. In particular $\ell\le3$.

## Stitching and the remaining direction pair

Choose one repair to modify, say the repair for $i$. At each of the $\ell$ vertices toggle its full horizontal star, i.e. all directions except $i$. Square parity on both of its shores is unchanged. Its common-direction bits now agree with the other repair, since exactly the cut just described has been toggled on the common directions. Apart from that replacement the only possible extra edits are at most $\ell$ toggles in direction $j$. Insert the $i$-direction bits of the other repair. The resulting graph $H$ satisfies both sets of oddness conditions. The choice of the repair to modify can be reversed, with the same vertex set. Its common-direction edits are **discarded** when counting the combined cost.

Only the 64 squares of the direction pair $i,j$ remain to be checked. Their parities in $H$ are all the same. Indeed the parity sum over the six faces of a three-cube is zero, since each edge occurs twice. Applying this with a third direction propagates the equality between parallel $i,j$ squares at neighboring addresses.

To exclude uniform even parity we need only a weak bound on the ordinary edge count. On an all-odd $Q_6$ with $m$ edges, the number of three-edge squares is $(5m-240)/2$. Every three-edge square has two wedges, i.e. pairs of incident selected edges, and every wedge belongs to one square. Thus
$$\sum_v (d_v-4)(d_v-5)/2=(5m-240)-8m+640=400-3m\ge0.$$
So $m\le133$. Counting the four odd six-cubes in either repair and allowing all three removals there shows that $G$ has at most $4\cdot133+3=535$ edges in the common directions. The other two directions therefore have at least 148. Partition those edges among the 64 squares. Each even square allows at most two selected edges, every other square at most three, so $G$ has at most $192-148=44$ even squares of this pair. At most $6+A+\ell\le17$ of them change parity in stitching. Uniform even parity is impossible. This argument uses no six-dimensional extremal classification.

## First finish by distance

Modify the repair with the larger number of common-direction edits. The discarding step saves at least $\lceil\Delta/2\rceil$ edits. If $\ell\ge1$ then
$$|G\triangle H|\le 14-\lceil\Delta/2\rceil+\ell\le12.$$
If $\ell=0$ there are at most six removals. Every all-odd eight-cube satisfies $Q(H)=2048-3|H|\ge0$, by the same wedge argument with $q(d)=(d-5)(d-6)/2$ and $(7|H|-1792)/2$ three-edge squares. Thus $|H|\le682$ and at most five additions are possible, for distance at most eleven. Both alternatives contradict the cited distance theorem.

## Second finish by even squares

Label the edits of any complete all-odd repair as $r$ removals and $a$ additions from $G$. Summing the pointwise lemmas of [Spread](SPREAD.md) now on **all** squares yields
$$ D+2B+2C\le7(r+a)+2N,\qquad 10r\le S+Q(H)+C,\qquad S+N=7r+B.$$
Here $B,N,C,S$ are as before with all directions included. There is no crossing bit, and each edge belongs to seven squares. The previous wedge identity and $|H|=683-r+a$ imply
$$D+2\le7r+a.$$

Modify the repair with the larger common-direction cost, costing seven per removal and one per addition. Before discarding any edit the two lists have cost $42+A$. Together their common portions contain at least $\Delta$ edits, of which at most $A$ are additions. Thus the dropped cost is at least half of $\Delta+6\max(0,\Delta-A)$. Stitching adds at most $7\ell$. For $\ell=0,1,2,3$ the dropped cost is at least $0,3,11,25$ respectively. Consequently $7r+a\le46+A$ and $D\le44+A\le52$. This contradicts the cited even-square floor. With the additional conclusion of [Four additions](FOUR.md), $A\le6$ and this route only needs $D\ge51$.

## Verification boundary

`Glue77.noEven`, `Glue77.noPairDistance` and `Glue77.noPair` check the stated arithmetic with explicit geometric and counting hypotheses. `Glue77.full` derives the weighted inequality from the full square, degree and wedge counts. `Glue77.maximum` also covers $A\le6$. The geometric construction, isoperimetric input, physical double counts and prior computational exclusions are mathematical or external-to-Lean inputs. There is no end-to-end Lean theorem here for the proposition at the start of this note.

For the first route, phase 35 uses earlier $D\ge45$, at least seven empty squares, and the impossibility of hitting those squares with three edges. It combines these with lower-distance counting and the exclusions at distance eleven, including 72 checked propositional refutations for the two final configurations. For the second route, [the phase 46 coverage record](../prior/closure.json) extends earlier eliminations through $D=51$, using that $D$ is odd at 683 edges. These are inherited results for exactly 683 edges. No re-execution of their large certificate archives is claimed here. The new deductions have no dependence on direction counts, the public unrestricted upper bound or the catalogue of all-odd extremizers.

Compile `lean -o Glue77.olean Glue77.lean` after `Spread77`. [Receipt](glue.json) records 3.047 CPU seconds with the dependencies precompiled.
