# Two costs of ten, with arbitrary column counts

**Theorem.** A square-free 683-edge graph of the eight-cube cannot have two horizontal repair costs 10 and five more costs 11, whatever the remaining cost and the direction counts. Consequently all eight costs sum to at least **88**.

The proof combines exact finite tests, ordinary mathematical deductions, and the inherited distance and defect inputs in [SUM](../roles/SUM.md). It makes no direction-profile, regularity or symmetry assumption on the graph. Standard cube isometries choose the coordinate names and origin for the calculation. The native inputs are [31-edit confinement](../roles/SUM.md) and the [32-edit variation bound](../mixed/TEN.md). None of the new native checks below has a Lean proof.

## Fixing the two repairs

Let axes 6 and 7 have cost ten, 0 through 4 have cost eleven, and 5 be the omitted partner. Call 0 through 4 active. Use fixed minimizing horizontal repairs $R_a$ for the seven named axes. The pivot $P=P_{67}$ is constant on every bit other than 5 by applying 31-edit confinement to the five possible triples. Thus $P$ is empty, a singleton, or an edge along 5. The full odd extensions $H_6,H_7$ from these triples are fixed, since each is read off from its own horizontal repair, the other repair and $P$. They differ by the full cut of $P$. Write $W,W'$ for their edit sets relative to the target.

For each active $k$ the pair pivots $S_k=P_{6k}$ and $T_k=P_{7k}$ differ by $P$. Their union with $P$, denoted by $F_k$, lies in one slab of constant bits $6,7,k$. It has at most five sites. Indeed at six the base bound for cost 31 is tight, with seven internal links. Nonowner distinguished spokes are then edited, owner spokes and all distinguished edges away from the sites unedited. Thus $H_6$ has six edits along 6 and total distance 16, impossible by oddness of full distances. See [TENS](../roles/TENS.md) for the price details.

## Empty pivot

Here $W=W'$ has the same number $a$ of edits on 6 and 7 and has size $10+a\ge15$. Only $10-a\le5$ edits are in the other six columns.

Suppose some active $k$ has no edits. The extension of $R_k$ from this common source toggles $|S_k|$ distinct $k$-edges. Since its distance is odd and at least 15, this count is even and at least four, hence exactly four. Write $e$ for the internal links of $S_k$. On the $k$-horizontal axes, toggling $S_k$ saves $a-1\ge4$ edits, so the horizontal boundary contains at least $16-e$ edits. At most eight are along 6 and 7, and at most five along the other axes. Thus $e\ge3$, and since $e\le4$, at least four of the other five edits touch $S_k$.

For each active axis $l$ with an internal link of $S_k$, take the triple $6,k,l$. Its cost is 32 and it varies on a distinguished bit. By TEN its colored union has at most four sites, so equals $S_k$. The color $l$ is empty. As in TEN, the common-link count is at most two, forcing equality in the four-gauge bound. The $l$ extension has exactly four edits along $l$, and of these exactly four minus the internal $l$-link count touch $S_k$. The remaining edits, one or more per linked direction, also occur in $R_6$ and $W$ away from $S_k$. A four-site shape with at least three links is a tree spanning three axes or a square with two links in each of two axes. All links avoid $6,7,k$. Ignoring axis 5 leaves at least two links in active directions. This requires at least two disjoint-from-$S_k$ edits among the other five, impossible.

Thus every active column has positive count, forcing exactly one each, $a=5$, and zero on axis 5. Apply the five-witness calculation in SUM, with 5 as the distinguished zero-count axis. That part uses only this edit pattern and the five costs eleven. It needs no condition on the cost of axis 5. No assignment passes on the 15 connected five-site shapes.

## Nonempty pivot

Translate to $P=\{0\}$ or $\{0,32\}$. Remote edits are those not touching these sites, shared by $W,W'$. On the pivot boundary they have complementary flags. Each horizontal repair has edit degree at most three at every site by optimality under a vertex switch. The own-column edit count of each full extension is odd and at least five.

For a singleton the six common spokes account for six horizontal incidences across both repairs. Each uses exactly three of these and has no other horizontal edit there. In particular $W$ edits the spoke in column 6 and not that in 7. By exchanging the pair and permuting active axes, take common spokes 0,1,2 in $R_6$ and 3,4,5 in $R_7$. Their partner-column counts coincide, equal to seven minus the total common remote count. They are even, at least four and at most seven, hence four or six. Distribute the remaining three or one remote edits, sorting within 0,1,2 and within 3,4. This gives 20 lists.

For an edge the connecting position is unedited, since a common edit there would use two incidences in addition to the five forced at each endpoint. The two partner counts are odd, since the corresponding own-column count differs by an even number. Each is at least three. Thus at most two remote edits lie on columns 0 through 5 by the same ten-incidence count as TENS. Enumerate all remote counts and the two boundary flags on each active column, sorting the five records. Infer the partner counts from the budgets of ten, then allow all their possible site flags subject to the incidence caps and lower limits on the two full costs. This gives 168 lists.

## Geometric checks

For each list apply the five-pivot checks from TENS, with one or two pivot sites as appropriate. For clarity, [two.py](two.py) builds every $F_k$ of size at most five in the constant slab containing $P$, by taking extra sites $U_k$. Enumerate the allocation of $P$ between $S_k,T_k$, each of which also contains $U_k$. Use the four-gauge price with the two known extension sizes. In either chart, if its total edit count is $n$, its $k$ count $x$, the chosen pivot $S$ and its link count $e$, the required horizontal hits are
$$(n-x+7|S|-11)/2-e.$$
After subtracting known hits at $P$, this requirement must agree in both charts because the remote part of the boundary is the same. Bound it above by the sum on all other columns of their remote counts capped at $|U_k|$. The estimated $k$ extension cost $11+x+|S|$, less twice the known $k$ hits, must reach 15 and agree in the two charts. This estimate drops the same unknown remote hits in both.

For two active axes compare the pivot sizes by symmetric difference and apply the three cost-32 inequalities in both charts. Finally two sets of required remote hits together use at most all remote edits plus those hitting both boundaries. For each non-omitted column count physical remote edges crossing both boundaries, capped at the column's remote count. In this last test the two axes of the compared cuts are excluded from the double hits.

No active-axis assignment covers all five. The numbers of partial assignments, including roots whose five domains are nonempty, are as follows.

| Pivot | Root | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Singleton | 17 | 1,585 | 594 | 89 | 23 | 0 |
| Edge | 64 | 1,137 | 272 | 39 | 4 | 0 |

## Total and replay

Any triple tying at 30 forces an eight-cost sum of at least 98 by [ZEROPLUS](../roles/ZEROPLUS.md). Otherwise each triple costs at least 31. A sum below 88 then requires the third smallest cost to be eleven, with either a minimum of nine, two tens and at least five elevens, or a single ten with seven elevens. SUM excludes nine, this argument excludes two tens, and [SINGLE](../roles/SINGLE.md) excludes the last case. These bounds are necessary conditions only.

Run `python3 -B two.py` on Linux or WSL with Python 3.10 or newer. The only external source files it imports are roles/double.py and roles/ztest.py from this stage. The program checks the final combinatorial enumeration, not the previously established finite inputs. The recorded run in [two.json](two.json) took 4.009 CPU seconds and peaked at 33,008 KiB.
