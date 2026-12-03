# Three full vertices at distances 4,4,8 exclude profile A

**Theorem.** If a square-free subgraph of the eight-cube with 683 edges has direction counts
\((88,85,85,85,85,85,85,85)\), three full vertices on one parity side cannot have mutual
distances \(4,4,8\). This holds for every placement of the roots, either parity side, and every
placement of the heavy axis. In combination with the earlier exclusions, the three-full same-side
A geometries still open are \(4,4,4\) (without a degree-four vertex on that side) and \(4,4,6\).
For \(4,4,6\), our [second theorem](FRONT446.md) forces a specific heavy direction
and at least three light axes with a facet of size 302 or greater. Only \(4,4,4\) survives in regular A.
The general eight-cube extremal number remains in \(\{682,683\}\).

## Physical input

Translate the vertex at distance four from both others to 0. The other two vertices are complementary
weight-four words. Permute axes and, if necessary, exchange those words to obtain roots \(0,15,240\),
heavy axis 0, and the even parity side. The known degree histogram on this side is
\(5^{91}6^{34}8^3\); each permitted physical edge belongs to exactly one star on this side.
[Three-root histogram](../../phase63/global/README.md)

Fix two coordinates \(i,j\) and their bits \(s,t\) to give a signed six-face \(F\). Define
\(k_F\) as its number of global roots, \(c_F\) as its number of local degree-six vertices on this
shore and \(S_F\) as the sum of the binomials \(\binom{d_F(v)}3\) on this shore. All local degrees
are at least three. The external six-face bound is \(4S_F+2c_F\le632\). With the local congruence
\(S_F\equiv32+c_F\bmod 3\) this yields the nonnegative integer loss
\[
   r_F=(316+2c_F-2S_F-3k_F-3(k_F\bmod2))/6 .
\]
The physical six-face enumeration and the fixed-direction identities give, writing \(m_{i,s}\)
for the number of global degree-six vertices whose missing pair contains \(i\) and whose \(i\)th
bit is \(s\), and \(L_{i,s}=\sum_{F\subseteq\{x_i=s\}}r_F\),
\[
 \sum_Fr_F=6,\qquad 5(m_{i,0}+m_{i,1})=8e_i-639-L_{i,0}-L_{i,1}.
\]
Writing \(f_{i,s}\) for the internal edge count of the seven-face, \(k\) for its root count and
\(u\) for the sum of the root-count parities on its fourteen signed six-faces, we also have
\[
 16 f_{i,s}+10m_{i,s}+2L_{i,s}=4888-37k-u.
\]
Counting the fourteen root quadrants gives \((k,u)=(2,8)\) on side zero and \((1,7)\) on side
one. The two right sides after division by two are \(2403\) on zero and \(2422\) on one.
[Directional identity](../../phase65/global/README.md) · [Signed facet proof](../../phase65/facets/Half65.lean) · [External six-face statement](https://github.com/zhelizhou/hypercube-c4/blob/47fa353234ddb9adeab83dd91abbae16e649a52b/q8/proof/six-face-bound.md)

## A cut on the signed directions

Let \(X_F\) count those degree-six vertices in \(F\) whose two missing directions are exactly \(i,j\).
Then \(c_F=k_F+X_F\). Substitution into the six-face bound gives
\[
    X_F\le k_F\bmod2+2r_F .
\]
Give each of the 34 physical missing pairs its two orientations. On the left and right copies of
the 16 signed coordinates \((i,s)\) each node has degree \(m_{i,s}\), and an arc
\((i,s)\to(j,t)\) has capacity \(k_F\bmod2+2r_F\). Feasibility requires a flow of 68 units.
For a cut with left set \(U\) and right set \(V\), its capacity is
\[
   \sum_{a\notin U}m_a+
   \sum_{b\in V}m_b+\sum_{a\in U,\,b\notin V}\mathrm{cap}(a,b).
\]
The verifier checks each value by this expression on the actual signed coordinates. This test
relaxes the symmetry of the underlying pair assignments and the locations of their vertices.

The seven light axes have total losses \(1\bmod5\) and the heavy axis \(0\bmod5\). Their sum is
12, so one axis receives five above its minimum. If that is the heavy axis, its five losses join
five different light axes, and the last two light axes must be paired. Otherwise the exceptional
light axis must be paired with every other light axis. Each resulting pair carries one whole unit
in one of its four signed faces. We try all such signs and all nonnegative \(m_{i,s}\) and integer
\(f_{i,s}\) allowed by the equations above. No regular-tournament assumption or prior facet
catalogue enters this calculation.

| Axis with five extra units | Signed rows before the flow cut | Rows after the cut |
|---|---:|---:|
| Heavy axis 0 | 139,776 | 0 |
| Light axis 1, in the heavy axis's block | 4,096 | 0 |
| Light axis 4, in the other block | 4,096 | 21 |

The last two rows use one representative of the exceptional axis within each block. The heavy
row counts all 21 possibilities for the unmatched pair of leaves. They have three orbits under
permutations of the three light axes in the heavy block and the four in the other block; the
verifier recomputes one representative of each and restores the multiplicities. Altogether it
runs 28,160 small flow problems. Each of the 21 survivors forces the light axes 5, 6, 7
to split into 296 and 302 edges, and axes 1, 2, 3 into 299 and 299. The remaining signed rows
have five orbits. The verifier checks an actual coordinate transporter for every row.
[Enumeration](signed.py) · [Cut calculation](cover.py) · [All 21 surviving signed assignments](proof.json)

## The five integer separations

At every even vertex consider each subset of the eight incident physical edges. A root must have
all eight. Any other even vertex must have five or six. If the vertex is distance two from a
root, its mask must omit at least one of these two differing axes: keeping both would close
their common square. The resulting 7,683 individual site and star choices include every graph
in the branch. In each signed two- or three-dimensional face at most one even vertex can keep
all its internal edges, since two distinct even vertices of that face lie at distance two.
These are the only new square-free inequalities needed by the five prices.

The other price rows are the eight direction counts, signed omissions, \(S_F-c_F=
158-3\lceil k_F/2\rceil-3r_F\), and \(c_F\le k_F+(k_F\bmod2)+2r_F\). On each equality the
multiplier may have either sign; on each upper bound it is nonpositive. Therefore the total
weighted physical score must be at least the summed right hand side. An independent verifier
maximizes the same linear score separately over every allowed star at every actual vertex.
Summing these local maxima gives a strict upper bound below the required score in all five cases.

| Extra axis bit-one losses incident to axes 1–3, 5–7 | Signed rows | Required score | Sum of site maxima | Gap |
|---|---:|---:|---:|---:|
| (0,1) | 3 | 1,424,281 | 1,415,136 | 9,145 |
| (1,0) | 3 | −1,462,905 | −1,468,330 | 5,425 |
| (1,3) | 3 | 1,282,173 | 1,281,202 | 971 |
| (2,2) | 9 | 411,719 | 406,706 | 5,013 |
| (3,1) | 3 | 2,273,772 | 2,262,678 | 11,094 |

The integer tariffs do not use the optional small-cube edge upper bounds offered to the discovery
LP. The native proof consequently needs no Q4/Q5 catalogue or Q7 extremal edge bound.
[Independent integer verifier](proof.py) · [Five certificates and checksums](proof.json)

## Reproduction and scope

From this directory run `python -B proof.py` with Python 3.10 or later. The standard library
suffices for the flow cuts, the coordinate transporters, and all five integer proofs. The initially
recorded verification took 5.688 CPU seconds. The optional LP discovery code in
[discover.py](discover.py) uses SciPy; solver output is unnecessary for the verification.

[Signed66.lean](Signed66.lean) proves the signed omitted-pair identity and its loss bound from the
actual Q8 edge function, Zhou's six-face premise and the side degree restriction. It also checks the
directed ticket inequality for any cut. The actual names are `Signed66.fullSplit`,
`Signed66.physicalCapacity` and `Signed66.incidenceCut`. The 28,160 cuts, five price tables,
the coverage argument and the final 448 exclusion are verified by the native integer proof and the
mathematical reductions above. [Tariff66.excludes](Tariff66.lean) proves the signed physical
tariff summation theorem over arbitrary allowed star domains. The [Lean 4.19.0 receipt](lean.json)
records 8.18 seconds for both new modules with six previously compiled upstream objects; only standard Lean
axioms occur. For a source rebuild run `python -B lean.py --lean /absolute/path/to/lean`; to reuse
those six objects add `--objects /absolute/path/to/objects`.

For geometry 446 the corresponding signed cuts force the heavy axis to be the unique common
axis of the two weight-four supports, and force at least three different light axes to have a
facet with 302 or more edges. This excludes regular A for this geometry. Joint pricing further
reduces 315 signed-array orbits to 307. [Full 446 theorem, exact scope and commands](FRONT446.md)

### Interfaces for full kernel verification of 448

The five site maxima described here were subsequently proved for all five cases in [direct448](../direct448/README.md). Use sites equal to the 128 even
addresses and masks equal to eight-bit Nats. For each JSON row `[tag,axes,base,w]`, use the
function `row_value` represented in [proof.py](proof.py). For `axis` the local entry is the
bit at that axis; for `omit` it is the degree-six omission on the specified sign. For `clique`
it tests containment of all two or three axes, for `stars` it is the cubic binomial minus the
local-full indicator, and for `full` it is just that indicator. All facial rows vanish off the
specified face. The signed tables can be chunked by vertex and checked by reflection using
integer arithmetic. Their five margins enter `Tariff66.excludes` directly after the five row
validity rules have been proved in the physical graph.

The larger remaining interface is normalization and cut coverage. For normalized roots define
the signed demands by summing `Axis65.missing` over the bit-fixed shore and define
\(r_F=\mathtt{Axis65.debit}/6\). The existing physical theorem `Axis65.directional`, the
half-axis arithmetic theorem `Half65.signedIdentity` in [Half65.lean](../../phase65/facets/Half65.lean),
and `Signed66.fullSplit` provide the numerical components. The half-axis arithmetic theorem
takes explicit counting identities; its physical signed-incidence derivation is given on paper.
An additional physical reindexing should map each degree-six vertex
to its unique ordered pair and transpose, prove the 16 column and row sums, and use
`Signed66.physicalCapacity`. To certify the cut list compactly, an independent backend need
only return the sets \(U,V\) for the 28,139 failing normalized rows and check their strict
integer cuts, together with the 21 signed survivors and explicit coordinate transporters.
Formal completeness also needs the reduction to the pair-star or star-plus-complement loss
shapes, the normalization of root words under cube isometries, and the existence of at least
one half-axis tuple generated by the finite search for each real graph. These links remain outside the current Lean declarations. The 7,683-entry per-case numerical front has separate direct Lean proofs.

A separate exploratory exact cover of the forty signed three-faces on one shore of \(Q_5\)
was run with [stars.cpp](stars.cpp). It found 116,272 ways to place all stars of degree at least
three so that every three-face has a star and no two chosen stars close a square. This small
calculation does not supply a premise of the 448 result.

