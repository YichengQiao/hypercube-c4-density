# An exact four-face price conditional on a specified seven-face

**Result.** Suppose a square-free graph with 683 edges has direction counts $(88,85,85,85,85,85,85,85)$ and is in the regular-tournament alternative. If both vertex parity classes have one vertex of degree 4, 85 of degree 5, 40 of degree 6 and two of degree 7, none of its fourteen light-normal seven-faces is isometric to any of the 8,254 archived seven-cube representatives. There is an explicit strictly positive rational gap even on the representative giving the weakest bound. This degree and facet exclusion leaves the general A case and the existence of a 683-edge graph open. The bank is a library of actual square-free seven-cubes and is not exhaustive. [Seven-face bank and regularity hypotheses](../../phase60/tournament/README.md)

The general inequality below applies to an arbitrarily specified physical seven-face, with the opposite layer unrestricted. Its input is the actual pattern of edges on the specified layer. In the recorded application the normal has 85 edges. The two-dimensional list of conditional maxima also allows other normal counts.

## Averaging a conditional integer query

Use Zhou, Ma, Yang, Ren, Yang and Li's rounded, cube-isometry-invariant integer query $Z(K)$ on a square-free physical four-cube $K$. The original maximum is $-37,440$ and its positive denominator is $D=64,512,000,000,000$. For either parity side let $n_d$ be its global degree counts. Write $P(n)=\sum_d c_dn_d$, where the eight rational endpoint coefficients $c_1,\ldots,c_8$ are recorded under `prices`. An actual 683-edge square-free graph satisfies
$$
 \frac{P(n^+)+P(n^-)}2+\frac{\sum_F Z(G|_F)}{1120D}
 \ \geq\ b,\qquad b=\frac{111832000377937523}{601295421440000000000}.
$$
Here $F$ ranges over the 1,120 four-faces, and $b$ is the authors' rational separation target minus their uniform rounding error. Every such graph is maximal by the published upper bound of 683. The endpoint histogram bound and the affine extension of the side profile prices to 683 are inherited: on an oriented ambient edge, its price is bounded by the maximum for its retention bit and endpoint degree, and averaging both endpoints gives the stated $c_d$. The single-side profile reclassification was previously checked against every one of the 645 published side columns. For provenance see [earlier price reconstruction](prior/README.md) and [the authors' finite proof](https://github.com/zhelizhou/hypercube-c4/tree/47fa353234ddb9adeab83dd91abbae16e649a52b/q8).

Choose a facet $H$, let $m$ be the count on its normal, and put $e'=683-m-|E(H)|$ for the opposite edge count. Define $U_a$ as the maximum integer query at a four-cube with $a$ total edges. For a fixed lower three-cube type $J$ define $V_{J,k,j}$ as the maximum among four-cubes extending $J$, having $k$ normal edges and $j$ upper three-cube edges. In both tables absent cells are omitted from maxima. The legal three-cubes have 99 orbits.

The 280 four-faces inside $H$ have a known score sum $S$. For each of its 560 three-faces $T$ put $J_T=H|_T$. For *any* integer prices $t,v,w$, one has
$$
\begin{aligned}
\sum_F Z(G|_F)\ \le& S+20e'w+280\max_a(U_a-wa)\\
 &+35mt+15e'v+\sum_{T\subset H}\max_{k,j}(V_{J_T,k,j}-tk-vj).
\end{aligned}
$$
The first line after $S$ bounds the 280 four-faces in the opposite layer. Each of its edges is counted $\binom{6}{3}=20$ times. The 560 remaining four-faces cross the layer boundary. Their normal edges total $\binom73m=35m$ and their upper horizontal edges total $\binom62 e'=15e'$. These are exact counts of the same physical graph. Summing the pointwise upper bounds cancels the three price terms. Any recorded finite choice of prices gives a proof regardless of optimality.

The table is rebuilt from 13,150,453 marked completions in the authors' original oracle. For each ordered pair of three-cube layers, every permissible normal subset is an independent set in their edge intersection. Simultaneously moving both layers by a three-cube isometry and swapping the layers exhaust the same quotient used by the original query. Both lower choices are recorded with the other side's edge count, so no one-sided anchoring is lost under a swap. For a supplied physical root the code reads the actual 280 four-faces and 560 three-faces. The separate audit evaluates selected four-cubes using the original raw signed flag program and separate Python coordinate geometry. [Integer root prices and scores](pricing.json) · [Independent checks](audit.json)

## Effect on the actual regular chart

The earlier 20-state facet sieve leaves exactly 761 members of the 8,254-graph bank, with 1,820 possible choices of interior heavy axis. The rooted price depends on the physical graph and its light normal; each of the 761 graphs is priced once. The older degree-profile, leaf and five-cube star gates leave 239,830 ordered pairs of degree profiles. The new prices exclude 54,562 to 155,012 of these pairs per root. The strongest row is bank index 7461, where 84,818 of the pairs remain. Every bank index here is zero based.

For a stricter comparison we also assigned 85 vertical incidences to the degrees of the fixed facet. On one parity of $H$, let $L_d$ count vertices of horizontal degree $d$. If $x_d$ of them have a vertical edge, the required conditions there are $0\le x_d\le L_d$ and $L_d-x_d+x_{d-1}\le n_d$, with $x_{-1}=x_8=0$. Compute the minimum vector forwards by $x_d=\max(0,L_d+x_{d-1}-n_d)$. Compute the maximum backwards by $x_7=\min(L_7,n_8)$ and $x_d=\min(L_d,n_{d+1}-L_{d+1}+x_{d+1})$. The forward vector must fit the bounds. All intermediate integer totals are available: starting at the minimum, increase $x_d$ up to the backward bound in decreasing order of $d$. Test the sum 85 against the two parity intervals. This criterion permits a choice of the actual vertical endpoints on the given facet; it does not prescribe or construct the unknown opposite layer.

Over the 761 roots this extra preliminary test leaves 176,238,455 pairs of a facet ID and an ordered pair of global degree profiles. The new rational bound rejects 65,188,800 and leaves 111,049,655. Of the ordered profile pairs, **46,084** pass the older gates and the vertical-incidence test on *every* one of the 761 roots yet fail the new rational inequality on every root. These include 52 pairs with identical parity profiles. For the equal-profile example in the first paragraph even the weakest root, bank index 3960, has integer total at most $-62,113,049,234,653$. Substitution gives the uniform shortfall
$$
 \frac{9659877186405103181}{37881611550720000000000}>0 .
$$
The other 7,493 bank members were already ineligible as light-normal facets under the regularity hypothesis. No member of the 761 is excluded for *all* degree profiles by this argument.

The independent audit checks 1,288 actual four-cube words, layer scores and all three integer multipliers for IDs 4, 3960 and 7461, and the uniform rational gap. A positive geometric control uses Minamoto's square-free 682-edge graph. All 560 crossing four-faces in a fixed direction satisfy the corresponding conditional maxima; their true score is $-134,913,086,093,696$ against a summed upper value of $-30,795,848,865,800$. [Minamoto's physical witness](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json)

## Reproduction and sources

From a public checkout, `python3 -B portable.py` in this directory stages the six small stage-9 price inputs in `prior/`, uses the public stage-60 seven-face bank and the verification copy of the 682-edge graph, then fetches three pinned upstream files. Each download is checked against its SHA-256 digest. For offline reproduction supply `--oracle-dir /path/to/files` with the upstream C++ file and the matrix and linear inputs together. Both modes run the complete conditional price and the independent physical audit in a new temporary directory. The offline run used 13.166 and 1.964 CPU seconds respectively, with peak RSS 208,628 KiB. The three public URLs were also downloaded and their byte hashes checked directly. Linux or WSL, NumPy and a C++17 compiler are required.

From this directory in the research checkout, run the commands below under Linux/WSL with Python 3, NumPy and a C++17 compiler. Use the stage-9 fetched source tree or follow its [pinned portable fetch and replay](portable.py). The main computation took 10.673 CPU seconds, 13.626 elapsed seconds and 208,404 KiB peak RSS. The independent control took 1.729 CPU seconds, 3.606 elapsed seconds and 154,532 KiB. Both use native exact integer or rational calculations. This stage has no new Lean claim.

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B run.py
python3 -B audit.py
~~~

The author proof, release, versions and the independent construction were checked on **3 December 2026 in China**. The search identified no public certificate deciding between 682 and 683. See [source dates and repository pins](sources.md).

