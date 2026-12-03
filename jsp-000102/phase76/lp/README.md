# A bound for two columns and the six remaining directions

Take any square-free subgraph of the eight-cube. Call two different directions $h,j$. Identify the 64 parallel $(h,j)$ squares with the vertices of a six-cube. Write $I$ for the vertices at which at least one $h$ edge is absent, $S=|I|$, and $T$ for the other vertices. Let $e_j$ be the count in direction $j$ and $L$ the total count in the six remaining directions. Then

$$\delta=64+S-e_j\ge0,\qquad 2L\le832+8S+9\delta.$$

**Consequence.** In profile $(88,85^7)$ let $h$ be the 88-edge direction. Under translation by a unit vector in any of the other seven directions its 40-element mask of absent sites has symmetric difference of size **at least 12**. Indeed, with $b$ the number of mixed $h$ pairs on the $(h,j)$ squares, $2S=40+b$, $S=21+\delta$ and $L=510$. Substitution gives $20\le17\delta$, so $\delta\ge2$, $b\ge6$ and the difference counts $2b$. This strengthens the [earlier unit bound of four](../../phase63/transfer/Short63.lean). It makes no change to the diagonal bound in that work. No existence or sharpness claim is made for profile A.

## Four horizontal copies

Each edge $e$ of the six-cube has four horizontal copies at the four bit labels $(h,j)$. Let $O_e$ be the subset of labels where the copy is absent. At any site $x$, take the $r_x$ neighbors in $I$ and the associated edges incident to $x$. Let $n_{x,c}$ count those edges with label $c$ omitted and put $t_x=\sum_c n_{x,c}$. Define

$$P_x=(r_x-1)(r_x-t_x)+\sum_c\binom{n_{x,c}}2.$$

This is the sum over all unordered pairs $e,f$ of the associated edges of $2-|O_e\cup O_f|$. For a pair of neighbors in $I$, the square through them has two opposite corners adjacent to both. Pair the term at $x$ with the term at the other corner. Together the four omission sets cover all four labels, because there is no horizontal square in any of the four layers. The terms sum to at most zero. This pairing is an involution without fixed points, even when all four sites belong to $I$. Thus $\sum_x P_x\le0$.

## Deficiencies and exceptional edges

Site $x$ can carry at most $1+\mathbf1_I(x)$ edges in direction $j$, since both $h$ edges at a site in $T$ are present. Its actual shortfall $\delta_x$ from this cap is nonnegative with sum $\delta$.

At each $x\in T$ designate its selected $j$ edge, or an arbitrary $j$ position when neither is selected. Call its two endpoint labels red. Count in $s_x$ those neighbors $y\in I$ for which this $j$ edge is not present at both $x$ and $y$. Every other edge $xy$ must omit a red label to prevent a square in direction $j$. Thus the two red counts sum to at least $r_x-s_x$. Every exception requires $\delta_x+\delta_y\ge1$.

At $x\in I$ let $s_x$ count neighbors $y\in I$ with $O_{xy}$ empty. Such an edge is counted at both ends. For each of the two possible $j$ positions at least one endpoint must lack that edge to prevent a square, so $\delta_x+\delta_y\ge2$. Summing the two exception bounds, each six-cube edge contributes at most its endpoints' combined shortfall. Hence $\sum_x s_x\le6\delta$.

## A linear certificate

The local inequalities are
$$
\begin{aligned}
r_x-2 &\le P_x+4(t_x-r_x)+3s_x &&(x\in T),\\
r_x &\le P_x+2t_x+s_x &&(x\in I).
\end{aligned}
$$

Here is a direct verification. Write $r,t,s$ for local counts and $B=\sum_c\binom{n_c}2$. For $x\in T$ the gap equals $(5-r)(t-r)+B+3s-r+2$. For $r=0$ it is positive. For $r=1,2$ use $t\ge r-s$, $s\le r$ and $B\ge0$. For $r=3,4,5$ additionally use $B\ge r-s-2$ from the two red labels. For $r=6$ apply the tangents $2n-3$ on red labels and $n-1$ on the other two to get $B\ge t+r-s-8$. All gaps are nonnegative. For $x\in I$ the gap is $r(r-2)+(3-r)t+B+s$. For $r\le3$ it is nonnegative, using $s\ge1$ if $r=1,t=0$. For $r\ge4$ use the tangent $(r-3)n-(r-3)(r-2)/2$ at each of four labels. The result is at least $(r-2)(6-r)+s$.

Sum the local inequalities. Each vertex of $I$ has six neighbors, so the left side is $6S-2(64-S)$. Use subscripts $T,I$ for sums within each set. The total local price is at most

$$4(t_T-r_T)+2t_I+18\delta.$$

For each of the 192 six-cube edges compare its occupancy $4-|O_e|$ with $2$ plus the number of endpoints in $I$. The total reference occupancy is $384+6S$. On $T$–$T$ edges occupancy is at most two by the two pairs of $h$ edges at both endpoints. On $T$–$I$ edges the difference is $|O_e|-1$, which can be negative. On $I$–$I$ edges it is $|O_e|$. Thus

$$t_T-r_T+t_I/2\le384+6S-L.$$

Combining the bounds gives the claimed inequality.

## Checks

    lean -j1 ./Translate76.lean
    python -B check.py

The Lean 4.19.0 theorems `Translate76.ordinary` and `Translate76.hole` prove the local scalar inequalities. `Translate76.bound` and `Translate76.gap` prove the aggregate arithmetic and profile consequence assuming the stated incidence inequalities. Only standard foundational axioms are used. The proof above supplies the geometric counting step. The Python check independently rebuilds the geometric quantities on explicit eight-cubes. Neither script assumes a numerical cube extremal bound, an external catalogue, or the existence of an A graph.
