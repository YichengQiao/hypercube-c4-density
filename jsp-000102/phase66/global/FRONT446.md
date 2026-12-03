# The remaining root triangle at 4,4,6

**Theorem.** Suppose a 683-edge square-free graph has profile A and three full
vertices on one shore with distances \(4,4,6\). Translate the root at distance four
from each of the others to zero, write the other two supports as four-element
sets, and call their unique shared direction \(h\). Then \(h\) must be the
88-edge direction. At least three different light axes have a facet of size
302 or larger. The regular-tournament alternative is excluded since every light
facet there has size at most 302, and the earlier 302-facet census excludes
three full vertices on either shore. Combined with the [448 result](README.md),
only \(444\) without a degree-four vertex remains for three same-shore full
vertices in regular A. [Signed facet bounds and 302 theorem](../../phase65/paper.tex)

Normalize the roots to \(0,15,113\). This gives four coordinate types: shared
axis 0, ordinary axes 1–3 and 4–6, and constant axis 7. The two ordinary classes
can be exchanged. Thus the candidate heavy axes have representatives 0, 1, 7.
The three-root degree histogram and the physical six-face loss construction are
the same as in [the 448 proof](README.md); here the total loss is seven. For each
axis \(i\), compute \(a_i\) as half the excess above seven in the sum of the
28 root-count parities on the signed six-faces normal to \(i\). The directional
identity reads \(5m_i=8e_i-635-a_i-L_i\). There are sixteen signed axis bins
\((i,s)\), one for each axis and bit. Their losses sum to fourteen, since each
of the seven face losses supplies two signed ends, counted with multiplicity.

## A pairing-independent cut

List the signed half-axis sums \(L_u,m_u\) from the axis and half-axis identities.
Only the stated \(Q_7\) edge upper bound of 304 is used when listing the possible
integer facet sizes. For \(U,V\) subsets of the sixteen signed ends, the two-copy
network inequality implies
\[
 m(U)+m(V)-68\le \sum_{u\in U,v\in V} b_{uv}+
                 2\min(L(U),L(V)),
\]
where \(b_{uv}\) is the parity of the roots in the signed face (zero for
coincident normal axes). In fact, each unit of signed loss on a face can
increase the capacity of either orientation by two. The total increment crossing
\(U\times V\) is at most the smaller budget on its two sides. A single auxiliary
network vertex implements exactly this relaxation. For every failing row the
Python verifier computes the displayed inequality for the returned cut, independently
of the max-flow calculation. It allows all actual pairings, even if different
loss units fall on the same signed face.

The first cut reduces **18,128** labelled half-axis rows to **63**. For these 63,
enumerate multisets of seven specific signed normal pairs with the required
margins. The search takes the least remaining end and tries every partner on a
different axis, in nondecreasing order for repeated copies of the same first
end. Every multiset has a unique sorted representation. There are **65,535**
pairings. A second verifier checks each rejected pairing's explicit signed cut
by
\[
 \sum_{j}\min(m_j,\sum_{i\in U}\mathrm{cap}_{ij})<m(U).
\]
It also counts **all** pairings independently as a coefficient of
\(\prod_{u<v,\,\operatorname{axis}(u)\ne\operatorname{axis}(v)}
(1-z_uz_v)^{-1}\), compares the number per row with the enumerator, and checks
uniqueness and the actual margins. This gives 54,741 independently certified
rejections and 10,794 surviving arrays.

The heavy role is 0 in every survivor. The following baseline is retained even
after the price refinement.

| Heavy axis | Large light facets | Explicit pairings at final cut | Survivors |
|---|---:|---:|---:|
| 0 | 1 | 1,785 | 0 |
| 0 | 3 | 34,290 | 7,890 |
| 0 | 4 | 10,800 | 2,904 |
| 1 | 4 | 2,110 | 0 |
| 7 | 1 | 4,010 | 0 |
| 7 | 3 | 12,540 | 0 |

In particular, solely on the regular subbranch, the same equations allow 12,
8, 32 half-axis rows for the three heavy roles. All their 45,840 pairings
fail the signed cut. This can also be checked directly without the auxiliary-vertex
screen by running [regular.py](regular.py).

## Joint physical pricing

The 10,794 arrays lie on 46 distinct labelled signed marginals. The root- and
heavy-preserving coordinate group permutes each three-axis block and exchanges
the two, for 72 maps. It gives 315 orbits of complete signed loss arrays and
11 orbits of signed marginals. These arrays are necessary data for a physical
graph. In the fixed-label coordinates the price for a marginal can be checked
on all its arrays at once. For each of the signed numerical tariff rows,
only the right side changes with the loss array. Compute the smallest permissible
total right side over all arrays in the marginal; compare it to the sum of the
physical site maxima. This step needs no LP feasible-point claim.

The joint search labels the marginal orbits 0 to 10 in
lexicographic order of the sixteen signed losses followed by the sixteen signed
omission counts. Marginal **9 is excluded**. The weighted score must be at
least **1,707,592** for each of its 45 normalized signed arrays, while all
7,683 physical site-star choices give a total at most **1,699,296**. The
integer gap is **8,296**. Its complete-array orbit count is eight, and there
are 270 labelled copies in the original 10,794. The final unresolved projection
therefore has **307 complete-array orbits**, **10 marginal orbits** or **10,524
labelled signed arrays**. Individually the still-open marginal indices are
0, 1, 2, 3, 4, 5, 6, 7, 8 and 10. The LP scans, including extra radius-one
clique and opposite-end wedge constraints, found no positive separation on
these marginals. A fractional solver status at these indices establishes no
physical realization. [Frozen 315-orbit baseline](residual.json) · [Integer
price](group446-09.json) · [Independent arithmetic](final446.json)

## Commands and costs

Run under Linux or WSL with Python 3 and a C++20 compiler.

~~~sh
python3 -B front446.py
python3 -B pool.py
python3 -B residual.py
python3 -B audit446.py
python3 -B final446.py
~~~

The pool run took 1.08 CPU seconds, the exact pair run 6.03 and the independent
cut and completeness check 2.63, each including its C++ compilation. The
integer price verification took 0.141 CPU seconds on Windows. The optional
regular-only calculation took 1.88 seconds with compilation. The LP discovery
runs used Linux SciPy/HiGHS, one thread, for 7.23, 10.17 and 14.06 CPU seconds
respectively, including the optional extra inequalities. The checked successful
tariff uses only `axis`, `omit`, `clique`, `stars` and `full`. The signed-six-face
semantic bridge is shared with the 448 proof; the 446 enumeration and the
frozen integer tariff are native.

