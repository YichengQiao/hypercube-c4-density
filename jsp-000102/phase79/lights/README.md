# Equality for three horizontal distances

This page gives the elementary argument. See [NEXT](NEXT.md) for the sum of at least 86, [FOUR](FOUR.md) for at most two distances equal to 10, and [STARS](STARS.md) for the unrestricted light-triple bound of 31. All three extensions assume a square-free target.

Let $G$ have direction counts $(88,85^7)$ and full distance $\tau\ge15$ to odd labellings. Write $d_i$ for the horizontal distance on both shores cut by direction $i$. Then
$$ \sum_i d_i\ge85.$$
At most three directions have $d_i=10$. For a square-free input in this profile, the distance hypothesis follows from the [earlier result](../../phase77/prior/39.md) with its external computational premises.

## An equality configuration

Use the notation and proof of the [universal three-cut threshold](../../phase78/triangle/README.md). Fix one minimizing horizontal repair $R_i$ for each axis of distance 10. Each pair among these has a canonical smaller-side pivot $P_{ij}$ of size $\ell_{ij}\le5$, since its six-axis discrepancy costs at most 20. Let $T_{ij}$ be the number of edits in $R_i$ along axis $j$. For each triple of distance-ten axes, $L=30$ forces $\tau=15$, and the triple construction gives color classes $F_i,F_j,F_k$ with sizes $f_i,f_j,f_k$ and $P_{ij}=F_i\cup F_j$. The full odd $H$ switched on $F_i$ extends $R_i$. Its column $i$ differs from that of $R_j$ only on the $i$ boundary of $P_{ij}$, of size at most $\ell_{ij}$. Hence
$$T_{ji}\ge5-\ell_{ij}.$$

In an odd cube of dimension at least three, all column counts have the same parity (sum the square occupancies for any two directions). In $R_i$ this combined parity over both shores is determined by the parity of the total count on the other seven axes after ten edits. It is even when $i$ is light and odd when $i$ is heavy. Consequently each light repair has an odd edit count in every other light column and an even count in the heavy column. On any common direction of two repairs the discrepancy has parity $\ell_{ij}$ by counting pivot endpoints. Thus light pairs have sizes $0,2,4$ and mixed pairs have sizes $1,3,5$.

Put $s=f_i+f_j+f_k$. The four-gauge inequality gives $E_5\ge s$. Therefore either $s=0$ or $s\ge4$. We have $s\le7$ by the sizes, and $s=7$ is ruled out by $L\ge7s-2E(s)\ge31$. For $s=6$, common-direction connectivity follows since six vertices in two or more components induce at most five edges. Hence all internal edges are common. No color is absent, since that would give a pivot of size six. Thus same-color edges number at most four (largest split $4,1,1$), and counting also the different-color internal edges gives
$$ L\ge42-E_8-4\ge31.$$

For $s=4$ or 5 there are exactly $s$ common internal edges, and the set is connected in common directions. It is a square, with a pendant vertex for size five. Indeed it contains a cycle, necessarily of length four. All four gauges are optimal and every edge attains the lower price. In particular the base full repair edits precisely two of the three distinguished edges at each colored vertex, all different-color internal edges, and no same-color internal edges. Write $e$ for the number of different-color internal edges and $K$ for the number of edited common boundary edges. By adding the three zero changes in distance from switching the colors,
$$0=8s-2(s-e)-2(2s+2e+K),\qquad K+e=s.$$
Common edges with neither endpoint in the colored set are unedited, again by price equality. Thus there are exactly $s$ edits in common directions.

## Three light directions

The case $s=0$ would require five edits along each of two light columns, leaving none for the four other light columns. For $s=4$ there must be a light pair $i,j$ with $\ell_{ij}=4$, since the three sizes sum to eight. In fact the following exclusion holds even when $k$ is heavy.

The pivot is the full square of four vertices, in common directions. The pair of repairs spends at least two edits on the two cut columns. Their column $k$ discrepancy costs at most four, while they spend at least $10-\ell_{ik}-\ell_{jk}=6$ edits on it. The square spans at least one common light axis. The pair has zero discrepancy there and spends at least two edits there. The discrepancy therefore costs at most $20-2-2-2=14$, whereas the four-site pivot needs 16.

Only $s=5$ remains, with three even pivot sizes summing to ten, necessarily $2,4,4$.

## Incompatibility of four light directions

If four light directions had distance ten, the size-two pairs would form a perfect matching $ij,kl$, since every triple has exactly one such pair. For triple $ijk$ the colors are $F_i=\{u\},F_j=\{v\}$ and $F_k=B$ of size three. The full repair makes five common edits and ten distinguished edits at the five vertices, using all fifteen edits. At each colored vertex the two edits in distinguished directions are precisely along the nonowner axes. In $R_i$ the column $j$ edits are therefore just the three edges from $B$ in direction $j$. Likewise in $R_j$ the column $i$ edits issue from $B$. The intersection of the two endpoint sets is exactly $B$, since all five sites have the same $i,j$ bits.

Now consider triple $ijl$. Its three-vertex class is determined by the same two repairs, hence is again $B$. Its singleton classes partition the same pivot $P_{ij}=\{u,v\}$. They must be exchanged, since otherwise $P_{ik}=P_{il}$, forcing $P_{kl}$ empty by synchronization on triple $ikl$.

Thus both triples have the same colored sites and the same partition into color classes. Their full labellings must agree on every internal edge since the edited ones are exactly the edges between different classes. But on these edges both full labellings come from $R_i$ by switching their respective singleton $F_i$. All internal edges are common to both triples, by connectivity in common directions. The labellings therefore differ on the boundary of $\{u,v\}$ within these five vertices, which is nonempty by connectedness. This is a contradiction.

## A heavy direction and two light directions

Suppose the light pair has pivot size four. Then $s=5$ by the same exclusion, and the mixed sizes are either $1,5$ or $3,3$. In the latter case the three color classes have sizes $1,2,2$. The five common directions are light. The base full repair makes five edits on them, and their edit counts have equal parity. Each must therefore be one. But all different-color internal edges of the square must be edited. At least one pair of parallel edges has both edges joining unlike colors. Otherwise at least one edge in each of the two directions is monochromatic, giving three vertices of one color. This contradicts the class sizes. The mixed pivot sizes must therefore be $1,5$.

If three lights and the heavy direction all have distance ten, let $i,j$ be the size-two light pair and $k$ the third light axis. Each of $i,j$ already spends at least eight edits on its six other light axes (at least three on the paired axis and one on each of five others). Its mixed pivot cannot have size one, as that requires at least four edits in the heavy column. Apply the previous paragraph first to $i,k$ and then to $j,k$. Both mixed pivots involving $i,j$ must have size five. The triple with these two lights and the heavy direction now has $s=(2+5+5)/2=6$, already excluded.

## Summing the distances

Order the eight distances. The smallest three sum to at least 30. If the third is at least 11, the total is at least 85. Otherwise the first three are 10 and all eight are at least 10. At most three can be 10 by the preceding arguments, giving 85. No sharpness or existence claim is made for this profile.
