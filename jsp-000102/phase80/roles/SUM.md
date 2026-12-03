# Triple sum 31 and a pair of light directions

For every triple of cuts whose positive costs sum to 31, the three pairwise discrepancy pivots of a hypothetical square-free 683-edge graph lie in **a single common five-dimensional face**. In particular if every triple containing a fixed pair costs 31, the pivot of that pair has at most one site. No direction-profile assumption is used here.

In **any profile with exactly one even column**, the only remaining way to have total cost 86 after the tests on this page is two distances 10 on **one even and one odd** column, with all six others equal to 11. This covers profiles A and B. For consistency with the profile-A terminology below, “light” denotes one of the seven odd columns and “heavy” denotes the even column throughout this note. Their actual sizes are immaterial. The [mixed computation](../mixed/) addresses the remaining case.

## Confinement

Use the notation and gauges of [the three-cut argument](../../phase78/triangle/README.md), with distances $d_i$ and the earlier hypotheses $\tau\ge15,\ D\ge53$. The pivot union $F$ has size $s$, and its internal counts are $E_5$ in the common axes and $E_8$ overall. In addition to
$$31\ge 7s-2E_8,\qquad 31\ge 2\tau+s-E_5,$$
we have
$$31\ge \tau+5s-E_5-E_8.$$
Indeed subtract the unflipped source distance from $L$ edgewise. Common boundary edges contribute at least one and all other common edges at least zero. Distinguished edges contribute at least zero unless both endpoints are colored, in which case they contribute at least minus one. The first and last inequalities and the induced-edge table force $s\le6$, and require $E_5=E_8=7$ if $s=6$.

Suppose some distinguished bit varies on $F$. Partition the sites by all three distinguished bits. The common links are internal to parts. For $s=2,3,4$ the maximum over proper splits is less than the required $s-1$, and for $s=6$ it is at most five. Only $s=5$ remains, with a square of four in one part and a singleton in another, $E_5=4$. The last inequality reads $31\ge36-E_8$. Thus $E_8=5$ and the singleton attaches to the square by a distinguished edge.

Both the four-gauge and the single-base inequalities are equalities. All four full odd sources have distance 15. In the base source, the distinguished internal edge is edited and its endpoints have different colors, neither of which is this edge's own direction. This is the only way to contribute minus one against the base. At each colored site the two nonowner distinguished spokes are edited by four-gauge price equality. One is counted twice, giving nine distinct edges. Common internal edges are edited exactly when their colors differ. Common edges away from the sites are unedited. No distinguished exterior edit away from $F$ is possible by equality against the base (it would have contributed one).

Normalize the common square to $0,1,2,3$ and its pendant to 4. The cut axes are $2,6,7$ and the colors at 0 and 4 are 6 and 7. This only uses isometries. Any color class boundary must be exactly half edited since its flip preserves distance. [pendant.py](pendant.py) therefore completes each coloring by choosing the prescribed number of ordinary exterior edits at each color. All possibilities among ordinary boundary edges are included. There are 6,995 supports after imposing $D\ge53$.

The physical check is the same as in [NEXT](../../phase79/lights/NEXT.md), including the separate nine-empty-square and four-cover inputs. Counts are 536,209 passing roles, 514,713 passing the cover bound, 1,777,444 propagation nodes and zero survivors. This excludes all distinguished-bit variation. If every triple containing $i,j$ costs 31, choose each third axis in turn to see that all eight bits are constant on $P_{ij}$. Here and throughout, fix the same minimizing repairs when taking different triples. Smaller pivot sides are unique in this range, since an equal split has a larger boundary.

## Two costs of ten

With triple sums at least 30, [the tied-triple bound](ZEROPLUS.md) rules out any tie when the total is 86. Thus the only possible cost multisets at total 86 are $9,11^7$ and $10^2,11^6$. Write $T_{ij}$ for the number of edits in horizontal repair $R_i$ along $j$. The odd extension of $R_j$ from a triple agrees along $j$ with $R_i$ after toggling the $j$-boundary of $P_{ij}$. Thus $T_{ij}+|P_{ij}|\ge15-d_j$. A direction of cost nine in the first multiset would need at least three edits on every other axis, impossible. Similarly, a cost of nine is impossible even at total 87 in any profile. The only extra multiset is $9,11^6,12$, where the six pivots comparing the first cut to a cost-eleven cut have at most two sites each, since only the cost-twelve axis could vary. The first repair would then need at least twelve edits.

If both cost-ten cuts are light, their pivot has even size by the column parity rule in the [light argument](../../phase79/lights/README.md), hence it is empty. Therefore $R_i,R_j$ agree on the overlap and extend by their union to an odd labelling (using the same gauged triple). Each must spend at least five along the other column. It must also spend odd counts along all five other light columns. Hence the full edit set $W$ has five edits along each of $i,j$, one along each other light axis, and none along the heavy axis. It is shortest, of size 15.

For each singleton light column $k$ project this full source to the horizontal shores of $k$, and compare to an optimal repair there. The differences on the two shores are cuts with total length at most $14+11=25$. By the same minority-size calculation as [NEXT](../../phase79/lights/NEXT.md) their union $S_k$ has size $t\le5$. If $e$ counts induced horizontal edges and $a$ counts horizontal boundary edits from $W$, then the saving is
$$3=2a-7t+2e.$$
The full optimum implies $3\le t$, since the cut changes at most $t$ edges along $k$. Thus $t=3$ or 5. For three, $a+e=12$, while $a\le2t+4=10$ and $e\le2$. For five, $a+e=19$, while $a\le14$ and $e\le5$. Consequently each site has both its $i,j$ edges in $W$ and leaving $S_k$, and each of the other four singleton edges crosses this horizontal boundary. In the three-site case the three $k$ edges must be different and avoid the singleton edit in column $k$, or a full shortening would result.

All five sets are horizontally connected by the attained link counts, hence each has fixed bits $i,j$ since all incident $i,j$ edges leave the set. Any two sets touch one of the same singleton edits in a third direction. Therefore they are in the same $i,j$ slab. Their union $B$ has at most five sites, by the count of $i$ edits. They intersect pairwise since they each have at least three sites. Thus $B$ is connected. If they all have size three, they are distinct by the requirement to avoid their own singleton and meet all the others. A four-site union could supply only four different triples. Thus $|B|=5$.

[double.py](double.py) enumerates the 15 connected five-site sets in six dimensions up to translations and permutations fixing the heavy axis. It grows by a neighbor at a time, which suffices by connectedness. For each of the five light axes, its singleton edge is incident with $B$. Try every such edge choice and every three- or five-site subset for $S_k$ with the required horizontal link count. No assignment satisfies the stated crossing and avoidance rules.

## Replay

Run `python3 -B sum.py` under Linux or WSL with g++ for C++20. It uses the two native kernels in phase79/lights plus pendant.py, double.py and ztest.py here. The timed replay in [sum.json](sum.json) took 5.72 CPU seconds and peaked at 125,948 KiB. The entire calculation is native. It does not regenerate the earlier exclusions or constitute a Lean proof.
