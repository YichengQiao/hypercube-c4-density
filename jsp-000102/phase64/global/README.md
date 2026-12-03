# Two direction counts at three full vertices

Let $G$ be a square-free subgraph of $Q_8$ with 683 edges. For $i=0,\ldots,7$ let $e_i$ count edges in direction $i$. Assume one parity side of $G$ has one vertex of degree four, 89 of degree five, 35 of degree six and three of degree eight. Then the three full vertices are pairwise at cube distance four. There are precisely two coordinates $i,j$ on which they all agree. We prove
$$
             2603(e_i+e_j)\le441705,\qquad e_i+e_j\le169.
$$
In particular at least one direction has at most 84 edges. The whole degree distribution is excluded for profile $A=(88,85,85,85,85,85,85,85)$, regardless of where the 88-edge direction lies. The degree-four vertex and its incident edges were left free in the proof of the direction bound. Existence of a 683-edge graph with unrestricted directions, and of an $A$ graph with three full vertices on one parity side and no degree-four vertex there, remains open. [Pair-distance and degree classification](../../phase63/global/README.md)

## Reduction to labelled vertices

Translate the first full vertex to zero. The supports of the other two have size four and intersect in two coordinates. Their four possible ordered column types each occur twice. Permuting axes within and between these types sends the roots to $0,15,51$. The two constant coordinates become 6 and 7, and the coordinatewise majority vertex becomes 3. Translating an odd vertex exchanges the parity sides. Edge counts simply permute, square-freeness is preserved, and the argument uses Zhou's bound on either chosen shore. For profile $A$ the sum on the constant axes is 170 or 173. No stabilizer invariance of the candidate graph is assumed. A separate finite control checks all 2,520 ordered relative pairs, all eight roles of the heavy axis, and all 256 translations. [Isometry control](isometry.py) · [Receipt](isometry.json)

## Pricing physical faces

On the chosen side of a signed six-face put $S=\sum_x\binom{d_F(x)}3$, $c=\#\{x:d_F(x)=6\}$ and $L=\#\{x:d_F(x)\le2\}$. Write $k$ for the number of globally full roots in this face. Restriction to the face deletes two directions at each vertex, giving $L\le1$ and $k\le c$. The contributions at degrees zero through six give $S+L=32+c+3t$ for an integer $t\ge0$. We use Zhou's published one-sided certificate $4S+2c\le632+5L$; this is the sole external numerical face inequality. In particular $0\le S\le159$. [Author's fixed proof](https://github.com/zhelizhou/hypercube-c4/blob/47fa353234ddb9adeab83dd91abbae16e649a52b/q8/proof/six-face-bound.md) · [Earlier independent replay receipt](../../phase61/upper/prior/q6.json)

The preceding constraints imply $2S+c-L\le316$ for all $k$, $S-c-2L\le155$ for $k\ge1$, and $S-c-2L\le152$ for $k\ge3$. These three bounds can be checked by listing the two values of $L$, the 33 possibilities for $c$, and 160 possibilities for $S$, or by integer arithmetic and the congruence. A two- or three-face has at most one vertex on a chosen side with all its free directions present. Two distinct same-side vertices on such a face differ in exactly two coordinates and their two full stars would fill that square.

The certificate gives a positive integer weight to each of 147 signed faces, comprising 15 two-faces, eight three-faces and 124 six-face inequalities (a face may carry different inequalities). Let $B$ be the sum of their weighted upper bounds, and $\phi_F(x,m)$ the contribution from vertex $x$ with star mask $m$ to the respective face score, multiplied by its weight. The count of a common-direction edge at a star is $b(m)=|\{6,7\}\cap m|$. Use degree prices $d_4=63070,\ d_5=229664,\ d_6=460683,\ d_8=0$. For each even vertex independently take the maximum
$$
     u_x=\max_m \left(d_{|m|}+2603b(m)-\sum_F\phi_F(x,m)\right).
$$
The three full roots have mask 255. Other vertices range over masks of weights 4, 5 and 6. If $x$ is at distance two from a root, a mask at $x$ cannot contain both differing directions. These restrictions leave 15,250 labelled star states before inspecting any of the 147 charges. They include every actual star, even though maximizers at different vertices need not coexist.

Adding the 128 inequalities counts every edge of directions 6 and 7 once, from its even endpoint, and gives
$$
2603(e_6+e_7)\le B+\sum_xu_x-(d_4+89d_5+35d_6+3d_8)
=40906476-3837700-36627071=441705.
$$
The difference from $170\cdot2603$ is 805. The proof uses a fixed integer table; the optional linear program used to find it plays no part in verification. [Certificate](common-certificate.json) · [Integer verifier](common.py) · [Per-vertex maxima and totals](common-checked.json)

## Consequences without direction information

Let $O$ count the signed six-faces with odd $k$, and let $Y$ count those with odd $k$ and $c>k$. On each face the integer constraints above imply
$$
2S+c+3(k\bmod2)\le316+4L+3\,{\bf 1}_{\,k\ {\rm odd},\,k<c}.
$$
Summing gives $2\sum S+\sum c+3O\le35392+4\sum L+3Y$. The rare histogram has $(\sum S,\sum L,\sum c,O)=(17620,6,119,52)$, so $Y\ge33$. Each contact requires a degree-six vertex whose two missing directions are exactly the coordinates fixed on its six-face. Each such vertex can pay for only one contact. Thus **at least 33 of the 35 degree-six vertices pay distinct odd-root faces**. The older toggle identity gives further restrictions distinguishing the two possibilities for the degree-four vertex. [Physical Lean proof](Matching64.lean) · [Preceding exact toggle identity](../../phase63/global/README.md)

At least five of the six signed six-faces on which the degree-four vertex becomes low must have odd $k$. One way to see this is to sum the following scalar inequality, valid for $L=0,1$,
$$
2S+c+3(k\bmod2)+6L+3k
\le316+4L+3c+6(k\bmod2)L .
$$
At the coordinatewise majority vertex 3, the three full roots forbid retaining both directions from any of $\{0,1\},\{2,3\},\{4,5\}$. There are at most five remaining directions. If it had degree four, checking the retained pairs against the three roots gives at most three qualifying odd-root faces among the six low faces. Consequently vertex 3 **has degree five**. It retains both common directions and one direction from each of the three pairs, leaving eight possible stars. All eight occur in 29-edge square-free reduced controls. [Physical proof](Center64.lean) · [Central-star enumeration](Median64.lean) · [Physical controls](controls.py)

An optional refinement evaluates six further integer certificates for the marked degree-four vertex. They remove 144 of the previously permitted 735 placements, or six of the 28 stabilizer orbits. Of 5,880 pairs of marked placements and eight central choices, 4,728 pass these cuts, making 75 of 99 chart orbits. These counts describe necessary conditions for general directions. [Integer recheck](audit.py) · [Joint marked and central placements](paired.py)

## Reproduction

Run from this directory with Python 3.10 or newer. All verification commands below use only the standard library. The published 682-edge input used by the physical control lives in the project's verification directory.

~~~sh
python3 -B common.py
python3 -B export_price.py
python3 -B isometry.py
python3 -B audit.py
python3 -B paired.py
python3 -B controls.py
python3 -B kernel.py --lean /absolute/path/to/lean
python3 -B price_kernel.py --lean /absolute/path/to/lean
~~~

The first certificate replay uses approximately 0.17 CPU seconds when it also checks $c$ through 32. The isometry control takes 0.03 CPU seconds, the marked-price check 0.53, the paired enumeration 1.33, and the physical controls 0.016. The seven-module clean build for the contact and majority theorems took 108.312 CPU seconds, 109.411 wall seconds, on Windows with Lean 4.19.0 and only its standard library. All reported axioms in those modules belong to the standard kernel basis. [Receipt](kernel.json)

The independent eight-module clean build for the coordinate-price theorem took 122.391 CPU seconds and 123.458 elapsed seconds. Its final entry points are `FacePrice64.rare169`, `FacePrice64.weakDirection` and `FacePrice64.noAll85`. [Clean coordinate-price receipt](price-kernel.json)

The coordinate-price formalization uses physical Q8 graphs, both directed incidences of every undirected edge, the true coordinate-square predicate, the one-sided six-face input and a true side degree list. The finite labelled-star check in PhysicalPrice64 uses Lean's native-reduction axiom; the independent Python verifier checks the entire table in integers. Coordinate translation and permutation back to arbitrary roots are proved above and checked independently in Python. The external six-face certificate is an explicit premise. [Site pricing](PhysicalPrice64.lean) · [Physical row proofs](FacePrice64.lean)

The exploratory LP used a different implementation from the verifier. The simplified direction certificate was found by HiGHS-IPM in about 0.14 solver seconds. Before reaching that formulation, an uncapped dual-simplex pilot was stopped after roughly 160 CPU seconds. Four bounded local six-face SAT probes consumed a further 34.531 CPU seconds and timed out at 180,000 conflicts per case. They supply neither an exclusion nor a lower bound. A relaxed feasibility check on the no-degree-four histogram yielded no exclusion. These search costs are separate from the verification commands. [Optional discovery program](search.py) · [Four local probes](common_face.py)

The unrestricted reference interval remains $682\le\operatorname{ex}(Q_8,C_4)\le683$ in the authors' public November 29 revision, checked December 3, 2026. [Paper v2](https://arxiv.org/abs/2611.27284v2) · [Earlier versioned repository checks](../../phase63/global/README.md)
