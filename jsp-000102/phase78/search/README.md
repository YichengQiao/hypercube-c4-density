# A signed corner count in the eight-cube

Let $G$ be a square-free subgraph of the eight-cube with 683 edges. Let $Z,C,O$ count, respectively, empty squares, squares with just two adjacent edges and squares with just two opposite edges. Write $D=Z+C+O$, $q(n)=(n-5)(n-6)/2$, $Q=\sum_v q(d_v)$ for the vertex degrees $d_v$. Then
$$
3C\ge 4Q+8,\qquad 9C\ge 4Z+21,\qquad 9D\ge 19Z+15 .
$$
We also prove $85(9C-4Z-20)\ge O$. These conditions apply to all profiles. None is asserted to be sharp.

## Signed discrepancies

The identities in this section allow any edge count $m$. At vertex $v$ let $E_i(v)$ indicate selection of the $i$ edge, and set $\sigma_i=2E_i-1$. Put
$$r_{vk}=-\sum_{i\ne k:\,ik\text{ square at }v\text{ even}}\sigma_i(v),\qquad
A_v=\sum_k q(d_v+r_{vk}),\qquad A=\sum_v A_v.$$
Here even means an even number of selected edges. For each diagonal $xy$ of each even square let $\epsilon_{xy}$ be the common product of signs along the two length-two paths from $x$ to $y$. **The product uses the incident signs at an intermediate corner.** Define $R$ by summing over these diagonals minus $\epsilon_{xy}$ times the number of exterior directions $k$ with $E_k(x)\ne E_k(y)$.

Then
$$ Q=2048-3m+Z-O,\qquad R=16Z-4O+A-8Q.$$
The first formula counts incident pairs. A square of occupancy $s$ contributes $s-1$ pairs, corrected by $+1$ for empty and $-1$ for opposite.

Here are the details of summing the [seven-dimensional signed identity](../../phase77/MARKS.md). On either shore cut by direction $k$, mark the endpoints of selected crossings. Use both choices of parity as $X$ in that identity. The two degree charges add to seven times the full-graph charge on the shore. The folded argument at $v$ is $3E_k(v)$ plus the count of $i\ne k$ with $E_i(v)=E_k(v+e_i)$. On an odd square this equality holds exactly when $E_i(v+e_k)\ne E_k(v)$. On an even square the criterion is reversed. Thus the folded charge equals $q(d_{v+e_k}+r_{v+e_k,k})$, using $q(11-n)=q(n)$ when the crossing is selected.

Let $o_k$ be the number of opposite squares whose two selected edges lie along $k$. The two shore weights sum to $4m+2o_k$. Indeed each pair of adjacent marked sites has at most one selected horizontal copy and gives an extra two units precisely when it has none. Each empty or opposite square lies in a horizontal shore for six different cuts. Summing the seven-dimensional identity over the two parities, two shores and eight choices of cut therefore gives
$$192m+12O+56Q+A=32\cdot4096+48(Z-O)+R.$$
Substitute the first formula for $Q$ to obtain the second.

## Corner prices

Empty squares have only nonpositive contributions to $R$. A two-adjacent square has one positive diagonal and one negative diagonal, giving at most six. A two-opposite square has two positive diagonals, giving at most twelve. This proves $R\le6C+12O$.

For a two-opposite square each endpoint of either diagonal $xy$ has exactly one selected incident edge in the square. Its discrepancy is at most
$$\min(d_x+d_y-2,14-d_x-d_y)
\le 6+\tfrac7{10}(8-d_x-d_y).$$
Let $o_v$ be the number of two-opposite squares through $v$. Let $c_v$ count all incident even squares in which exactly one edge at $v$ is selected. Then $o_v\le c_v\le d_v(8-d_v)$. For a missing direction $k$ at $v$, write $c_{vk}$ for the number of such mixed corners involving $k$. We have $d_v+r_{vk}\le 7-c_{vk}$, as at most $7-d_v$ other directions are missing. Using $q(n)\ge5-n$ gives $A_v\ge c_v-2(8-d_v)$.

Consider the integer slack
$$g_v=30 A_v+160 q(d_v)-[20+21(4-d_v)]o_v.$$
We have $g_v\ge o_v$ except at $(d_v,o_v,c_v,A_v)=(4,8,8,0)$, where $g_v=0$. This follows by checking $d_v=0,\ldots,8$ with the two previous bounds and $A_v\ge0$. The code and Lean both check this small scalar implication. Summing the discrepancy prices gives, with $G_*=\sum_v g_v$,
$$30(R-A)\le180C+280O+160Q-G_*.$$

## Exceptional vertices require a paying neighbor

Write $M=\sum o_v$ over nonexceptional vertices. Then $G_*\ge M$. At an exceptional vertex every $r_{vk}$ is 1 or 2, because $q(4+r_{vk})=0$. Every selected direction must therefore occur at a mixed corner. Each missing direction has $c_{vk}\le2$ by $1\le r_{vk}\le3-c_{vk}$. Since there are eight mixed corners altogether, each of the four missing directions has two. This forces all three pairs with the other missing directions to have even squares. All eight directions occur in two-opposite squares since $c_v=o_v$.

Suppose all neighbors were exceptional. Consider
$$\sum_i \sigma_i(v)(d_{v+e_i}-4).$$
Twice this expression sums the signs of all length-two walks from $v$. Return walks give eight. On an odd square the two paths cancel. On an even square they give twice the sign product at an intermediate corner. In the six squares with both edges missing at $v$ this product is $+1$ for empty squares and $-1$ for two-adjacent squares. In each of the eight two-opposite squares the product is $-1$. In an even square with both edges present at $v$ it is $-1$.

There can be no two-adjacent square with both incident edges selected or both missing at $v$. Either type would give a mixed corner at a neighbor, which is impossible there since every mixed corner at an exceptional vertex belongs to a two-opposite square. The displayed sum therefore equals $4+6-8=2$. But it must vanish, since all neighbors have degree four. Thus every exceptional vertex has a nonexceptional neighbor and shares a two-opposite square with that neighbor.

For each exceptional vertex choose one such square and neighbor. A nonexceptional vertex together with an incident two-opposite square can receive at most two choices, one from each of its neighbors in that square. There are therefore at most $2M$ exceptional vertices. Counting all two-opposite corners now gives $4O\le M+8\cdot2M=17M$.

Finally set $m=683$, so $Q=Z-O-1$. Substitute in the two bounds on $R$ to obtain $3C\ge4Q+8$ and $85(9C-4Z-20)\ge O$. The latter gives $9C\ge4Z+21$ if $O>0$. If $O=0$, the first gives $9C\ge12Z+12$ and $Z\ge1$, with $9C=24$ impossible at $Z=1$. Averaging the two bounds on $9C$ with weights $3/4$ and $1/4$ and rounding gives $9D\ge19Z+15$.

## Checking

    lean -j1 Corner78.lean
    python -B verify.py

The Lean 4.19.0 kernel checks the scalar price and aggregate arithmetic under the displayed combinatorial inputs. The input identities and incidence arguments are paper proofs. The Python program reconstructs these inputs for six concrete graphs including an example with an exceptional vertex. No external cube bounds, catalogues or SAT results are required.
