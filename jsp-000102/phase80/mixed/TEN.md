# A single direction of cost ten

For any hypothetical square-free 683-edge graph, let one cut i cost ten and the other seven cost eleven. Fix its minimizing horizontal repair. **At least one edit lies along every other direction.** The [companion argument](../roles/SINGLE.md) uses the resulting singleton edits. We assume the prior lower bounds of 15 on full repair cost and 53 on even squares. We use the nine empty squares and the obstruction to a four-edge cover in two finite tests. No direction-profile assumption is needed.

## Splitting five colored sites

In any triple of costs $(10,11,11)$ use the notation of the [31-edit confinement proof](../roles/SUM.md). Denote the three distinguished axes by $i,j,k$ for now, the color union by $F$ of size $s$, its common and entire link counts by $c,e$, the base by $H$, and the three switched full extensions by $H_a$. Write their four costs as $D_0,D_i,D_j,D_k$. They are odd since each fully odd graph has even size (all eight direction counts have equal parity). The two bounds
$$D_0+D_i+D_j+D_k+2s\le64+2c,\qquad D_0+5s\le32+e+c$$
are proved for actual repairs by Pair80.sums. If any distinguished bit varies on the union then $s\le5$ by Split80.variation.

We prove that *five is impossible in this last statement*. The induced link bounds give $c=3$ or 4 and $e\le5$. The second inequality and oddness force $D_0=15$. In the unscaled second inequality, the local price is the horizontal cost minus the base cost. On each common edge touching exactly one site it is at least one, on each distinguished internal edge it is at least minus one, and on other edges at least zero. On a distinguished boundary edge equality requires that the base edits the edge exactly if it is not along the color of the site. On a distinguished internal edge equality requires different colors, neither matching the axis, and a base edit. Off the sites any distinguished edit costs one unit of slack. Thus with zero slack the full extension on each distinguished axis $a$ pays $s-r_a$ in that column, where $r_a$ counts its internal links. Every distinguished boundary spoke is then edited by its own extension, as is each distinguished internal edge.

If $c=3$ then $e=5$ and both inequalities are tight. Thus all four costs equal 15 and $r_i=0,r_j=r_k=1$. But five vertices inducing five links in a cube form a square plus a pendant vertex. This follows by bipartiteness, the existence of a cycle, and the absence of a vertex off the square with two neighbors on it. Only one direction occurs exactly once.

If $c=4$, the split must be 4+1 and its four sites form a common square. If $e=4$ the second inequality is tight and $D_j=16$, impossible. Thus $e=5$, the pendant is attached along a distinguished direction, and the slack in the second inequality is exactly one. If the pendant points along $i$, each of $j,k$ would have an even extension cost unless at least one price in its column were slack. This would require two units. Exchange $j,k$ if necessary to have the pendant point along $k$. Then $j$ needs the sole unit of slack. All other positions attain their lower bounds. In particular the internal $k$ edge has colors $i,j$ and is edited, and $D_i=D_k=15$.

All common internal edges are edited exactly when their colors differ and common edges disjoint from the sites are unedited, by equality in the second inequality there. Indeed for an internal edge the horizontal cost minus the base cost is zero precisely for an unedited same-color or edited different-color edge. In column $j$ there are just two possibilities.

1. A single exceptional boundary spoke reverses its usual base status. Then the extension $H_j$ omits that spoke and costs 15. All edits touch the sites.
2. There is one edit disjoint from the sites in column $j$. Then $D_j=17$. Fourteen edits touch the sites.

## Two finite tests

Fix $F=\{0,1,2,3,4\}$, $k=2,i=6,j=7$. The central square spans directions 0 and 1. Label all sites by arbitrary distinguished colors with the two nonowner colors at the attachment, in either order. Prescribe the distinguished edits and the internal common edits as above. The boundary of each color must be half edited, except color $j$ in case 2, where it has one fewer edit than half. This follows by subtracting the two full distances. Choose the remaining common boundary edits freely subject to those counts. A subset of a shortest edit support cannot itself be shortened by a vertex cut, since replacing the subset in the symmetric difference would shorten the whole. Test this on all 32 subsets of $F$. In case 2 a core of fourteen edits needs at least 46 squares of odd edit parity since the last edit can add at most seven. Normalize the core by the square-axis interchange and by all permutations of directions 3,4,5. These preserve the distinguished labels. Try **all** exterior $j$ positions for each normalized core. Filter final supports at 53 squares of odd edit parity.

| Script | Complete supports tested | Roles after cover | Physical nodes | Survivors |
|---|---:|---:|---:|---:|
| oreplay.py | 7,037 | 425,705 | 1,290,930 | 0 |
| dreplay.py | 97,534 | 5,075,986 | 11,871,227 | 0 |

The first list had 74,820 entries before quotienting. The second started with 7,509 eligible cores before quotienting. The native [propagation checks](../../phase79/lights/NEXT.md) leave no open node. Run both scripts under Linux with Python 3.10+ and g++ supporting C++20. They used 12.88 and 29.54 CPU seconds including compilation, peak 395,624 KiB. This completes the five-site exclusion for any triple with these three distances, provided a distinguished bit varies.

## Charging internal links twice

Fix any other axis $j$ and let $P=P_{ij}$. Its six-direction boundary costs at most 21, so its size is at most five. If its size is at least four it has an internal link along some common direction $k$, since $6|P|>21$. The triple $i,j,k$ varies on a distinguished bit and hence has union of size at most four. So $P=F$ has four sites and color $k$ is empty.

Run this argument for **each** common axis $k$ with links in $P$. Since the union varies, splitting shows $c\le2$. The first inequality is tight, all four costs are 15 and $c=2$. There are two nonempty groups of fixed distinguished bits. Indeed a proper split into three or more groups would leave at most one common link. As the chosen internal link is along $k$, the $i,j$ bits are constant.

First-price equality forces each distinguished internal $k$ edge to be edited with different endpoint colors (both are nonowners), and every boundary $k$ edge to be edited since color $k$ is empty. This follows by testing the bits in Local80.localBound, with the common-internal term set to zero for distinguished links. The base equals $H_k$ and spends four edits in column $k$. Exactly $4-r_k$ of them touch $P$, hence at least $r_k$ away from $P$ are present in $R_i$ unchanged. Adding these disjoint charges over $k$ costs at least the entire internal link count $e$ in $P$. The same pivot is used throughout since the smaller sides are unique. The argument only counts edits of the fixed $R_i$.

From any one of the triples, the two extensions $H_i,H_j$ are tied and differ on the full boundary of $P$. Hence $H_i$ edits half this boundary, namely $16-e$ edges. At most four are in column $i$. The rest also occur in $R_i$. Together with the disjoint outside edits this gives $d_i\ge12$, impossible. Therefore every such pair pivot has size at most three. Since $15\le11+T_{ij}+|P|$, the asserted result follows.
