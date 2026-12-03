# Fifteen changes from an odd 682-edge graph

**Computational proposition.** If a four-cycle-free 683-edge subgraph `G` of the eight-cube differs in 15 edges from an all-odd 682-edge graph `H`, then `G` has at most **59** even squares. This covers every direction profile and every such source. It leaves other source sizes and distances open.

We use [Theorem 1 of phase 39](../../phase77/prior/39.md) that every four-cycle-free 683-edge graph has distance at least 15 from every all-odd graph. This is a prior computer-assisted input. Its underlying large archives are outside this replay. The other input is [Theorem 3 of the present paper](../paper.pdf) on four parallel additions. [The ring supplement](../ring/README.md) explains the normalized inputs of `Upper88.sharp` and the unconditional sharp 680-edge example `Witness88.attained`.

## Counting full squares

Write $A=G\setminus H$, $M=H\setminus G$, $U=H\cup G$. Their sizes are 8, 7 and 690. All-odd means one or three selected edges on every coordinate square. Every four-cycle of the cube is a coordinate square, since the four steps must pair by direction and cannot immediately reverse.

Put $q(d)=(d-5)(d-6)/2$, and sum it over vertices to get $Q$. Write $F$ for the number of full squares and $O$ for the number with exactly two opposite edges. On a nonempty square the number of selected corners equals its edge count minus one, plus the full indicator minus the opposite indicator. Each pair of edges incident at a vertex determines one corner. Each edge occurs on seven squares. Since $\binom d2=q(d)+5d-15$ and $U$ has no empty square, summing gives
$$F(U)=3|U|-2048+Q(U)+O(U)=22+Q(U)+O(U).$$

If $D$ counts the even squares in $G$, then $(105-D)/2$ is the sum over squares of half the number of changes on that square, rounded down. Every full union square has an odd number of additions and at least one deletion. Thus $D\le61$ and $D$ is odd. Assume $D=61$. Then there are exactly 22 full squares, $Q(U)=O(U)=0$, and every square with at least two changes is full with exactly one addition and one or two deletions. In particular additions cannot share a square and form a matching.

Union degrees are 5 or 6. Source degrees are 4, 5 or 6, and at any addition endpoint they are at most 5. A degree-4 vertex requires an addition. The same corner identity gives $Q(H)=2$. In the two bipartition classes the degree sums are equal, and so are the corner sums since every three-edge square contributes one corner to each class. Thus exactly one vertex per class has degree 4. Call these two vertices exceptional.

On each square through an addition $xy$, at least one transverse arm must be in $H$. Otherwise oddness forces the opposite edge into $H$, and $U$ has an opposite pair. The opposite edge is in $H$ exactly when both arms are in $H$. Such squares are full in $U$ and are called blockers of $xy$. Counting arms gives precisely
$$d_H(x)+d_H(y)-7=3-[x\text{ exceptional}]-[y\text{ exceptional}]$$
blockers.

Each deletion must be the sole deletion on at least two full union squares. Otherwise restore it and remove the addition on the only newly full square, or any addition if none is newly full. This gives a four-cycle-free 683-edge graph at distance 13 from $H$, contradicting the prior distance theorem. Also at most four changes occur at each vertex, since toggling its eight incident edges in $H$ preserves oddness and would otherwise strictly shorten the distance.

## Three possibilities for an anchor

Some deletion belongs to at least four full squares since $22>3\cdot7$. Fix any four of them. Cube translations and coordinate permutations put the deletion at $xy$ with $x=0$, $y=1$ on axis 0. Each of the four distinct transverse axes carries a unique addition, either opposite $xy$ or incident to $x$ or $y$. There is at most one incident addition at each end. Permute the axes to put the $p$ opposite additions first on axes $1,\ldots,p$, and interchange the endpoints if necessary so the first lateral addition is at $x$.

* $p=4$ is excluded by Theorem 3. All supporting arms lie in $H$, and the conclusion is $|G|\le680$.
* $p=2$ has lateral additions at $x$ along axis 3 and $y$ along axis 4. The first formula uses only the preceding counting conditions.
* $p=3$ has a lateral addition at $x$ along axis 4. The second formula uses the following additional consequences.

Use subscripts for flips of distinct coordinates. Here $xy,x x_i,y y_i$ belong to $H$ for $i=1,2,3$. The degree of $x$ is 4 or 5. To rule out 4, take the signed adjacency matrix $B$ with sign positive on source edges and negative on absent cube edges. Then $B^2=8I$ because odd squares make the two length-two paths to any distance-two vertex cancel. As $B\mathbf1=2d_H-8\mathbf1$, we get
$$(B+2I)(d_H-5\mathbf1)=2\mathbf1.$$
This is also [`Signed88.field`](../Signed88.lean). At degree 4 the signed neighbor sum must be 4. The four selected neighbors would be $y,x_1,x_2,x_3$. The first contributes at most 1 and each of the others at most 0. The unselected neighbors jointly contribute at most 1 since they are on one bipartition side. Hence $d_H(x)=5$. The remaining three axes are interchangeable, so fix the fifth selected arm along axis 5.

For distinct $i,j$ among $1,2,3$, oddness at $x$ forces exactly one of $x_i x_{ij},x_j x_{ij}$ into $H$. The same holds at $y$. Each of the additions $x_i y_i,x_j y_j$ needs at least one of its two arms. Thus each gets exactly one. Neither has a blocker in the other's direction and $x_{ij}y_{ij}$ is absent from $H$.

Let $\delta_i$ count exceptional endpoints of $x_i y_i$. Besides the anchor blocker, this addition has $2-\delta_i$ blockers, all along axes $k=4,5,6,7$. Each needs a deletion among
$$x_i x_{ik},\qquad y_i y_{ik},\qquad x_{ik}y_{ik}.$$
These twelve triples are pairwise disjoint and exclude $xy$. The arm slots have different base addresses or directions, and a parallel slot's flipped pair uniquely identifies $i,k$ since the index ranges are disjoint. Hence the three pools of twelve slots each need at least $2-\delta_i$ deletions and as many selected source parallels. At least four of the six non-anchor deletions are in these pools. At most $\sum_i\delta_i$ are outside.

Finally an extra full square through $xy$ in directions 5, 6 or 7 would have its addition opposite $xy$ or incident to $y$. The first gives four parallel additions. The second gives a choice of two parallel and two lateral additions, already excluded by the first certificate after a fresh normalization. Thus the exclusions in the second formula are acyclic.

## Physical variables and replay

[`model.py`](model.py) constructs all 1,024 edges and 1,792 squares. The spin of a vertex is a bit. For axis $i$ the source edge bit is the XOR of its endpoint spins and the parity of the lower $i$ address bits. The latter reference has odd parity on each square. Its difference from any all-odd graph has even square parity and therefore equals a spin difference. Path sums from zero are well defined because adjacent coordinate steps may be interchanged and repeated steps cancelled. A common spin flip fixes the spin at zero.

Set the source, addition, deletion and exception variables from the physical graph. Mark two private squares per deletion. The prefix counter for each list of literals records whether its first entries contain at least $j$ true literals. The recurrence is the previous threshold $j$ OR the conjunction of the new bit and previous threshold $j-1$. For the outside-pool bound, the six negated exception flags and the outside deletions sum to at most six and at least four. Two padding bits complete this sum to six. This explains how an assumed graph extends to a satisfying assignment of the appropriate formula.

From this directory, use Linux or WSL with Python 3.10+ and GCC.

```sh
python3 -B test.py
```

The command rebuilds both formulas, verifies the DIMACS and uncompressed DRAT hashes against [`p2.json`](p2.json) and [`p3.json`](p3.json), compiles [`drat-trim.c`](../../../proof/q6_recheck/drat-trim.c) in temporary directories, and checks both complete refutations. The generator incorporates the needed code from phases 34 and 36. Replay needs neither archive nor a SAT solver.

| Parallel additions | Variables | Clauses | Conflicts | Compressed proof bytes | Generation CPU s | Initial C check CPU s |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 23,015 | 306,921 | 43,845 | 2,863,155 | 4.96 | 5.10 |
| 3 | 29,983 | 334,866 | 101,019 | 6,897,835 | 16.04 | 16.72 |

A separate read-only replay took 23.50 CPU seconds and 25.17 wall seconds. Two earlier inconclusive tests of the three-parallel case took 13.54 and 15.81 CPU seconds. Optional rediscovery in a disposable copy with `python-sat==1.9.dev25` uses `python3 -B test.py 2 30` and `python3 -B test.py 3 60`. The last argument requests a wall-time interrupt. Successful rediscovery overwrites the respective proof and receipt.

The graph-to-formula implication above is a mathematical argument. Independent native C verification establishes unsatisfiability of the two generated instances. This combined result has no end-to-end Lean certificate.
