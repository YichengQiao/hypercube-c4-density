# How many axes can admit a repair with three removals?

This argument applies to any square-free graph $G$ on $Q_8$ with at least 683 edges. It assumes $D\ge53$, where $D$ counts the coordinate squares with an even number of selected edges. The condition for graphs with **exactly** 683 edges follows from the earlier [computational exclusions](../prior/46.md). The new arithmetic and local lemmas use no direction profile.

For a cut along one axis, write $H$ for the number of even horizontal squares in $G$. Use the repair, charges and waste defined in [Four additions](FOUR.md), allowing arbitrary numbers $r,a$ of removals and additions. The total number of blockers is $B$ and the total nil count is $N$. Let $m_x$ be the number of incident removals at $x$, and write
$$C=\sum_x {m_x\choose 2},\quad S=\sum_x m_x d_K(x),\quad J=\sum_x m_x\,1_T(x).$$
The following four counting inputs define `Spread77.Counts`.
$$
H+2B+2C\le6(r+a)+2N,\quad
10r\le S+Q+C,\quad
S+N=6r+B+J,\quad
J\le r+W .
$$
For the first inequality sum `Spread77.square` over all horizontal squares. It checks every original and repaired four-bit word around a square with the stipulated square-freeness and oddness. Each edit belongs to six horizontal squares. Each incident pair of removals belongs to one, and distinct pairs sharing a square are counted separately. The blocker and nil counts are local counts for every removed side (both neighboring repaired sides present or both absent respectively). The second inequality is the sum of `Spread77.vertex`, using $\sum m_x=2r$. Equivalently, the difference at each vertex is $q(d_K(x)+m_x)\ge0$. The third is the sum of `Payers77.Instance.sumDeg` over the removals, by counting the six transverse directions at each. For the fourth, each removal accounts for at most one incidence unless both endpoints are over $T$, in which case it also contributes to $W$.

`Spread77.horizontal` now gives
$$H\le 6a+2W+2Q.$$
By the repair budget and $Q+Q'\ge4$, we have $2a+Q+2W\le4r-2$. Consequently $H\le8r-4+2a$. When $r=3$, `Five77.fourAdditions` gives $H\le28$ and $r+a\le7$. The separate proof in [Four additions](FOUR.md) gives $H\le26$ and $r+a\le6$.

Suppose three distinct axes admit such repairs. Write $I$ for the number of even squares whose two directions are among these three. Such a square contributes once to the three horizontal counts, every other even square at least twice. Thus $2D\le H_1+H_2+H_3+I$. Each pair among the selected axes is horizontal to the third. Every even square with that pair must touch an edit of that third repair. An edit belongs to at most one square with a prescribed pair of directions. Therefore $I\le\sum_i(3+a_i)$. Already the weaker estimates from `Five77.fourAdditions` give $2D\le3(28+7)=105$, impossible. **At most two axes** admit a repair with three removals. By `Sharp76.threeDeletions` every repair on each of the other axes removes at least four edges.

## Lean scope

`Spread77.noThree` takes as explicit hypotheses the three `Counts` records, the two inter-axis counting inequalities and $D\ge53$. Its three physical instances supply the budgets and the four-addition bound. The pointwise square and vertex inequalities are kernel-checked. Their summation to the required global counts and the identification of the three instances with cuts of the same graph are mathematical steps here. The result is independent of the finite placement test in `third.py`.

Compile `lean -o Spread77.olean Spread77.lean` after `Five77` as in [Rebuild](README.md). [The additional receipt](spread.json) records 1.28125 CPU seconds with the dependencies precompiled.
