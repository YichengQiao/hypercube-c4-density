# A strict mean reserve at each of ten high-scoring seven-cubes

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

The project inequalities give **π ≤ 0.590882363799180616** (rounded upward). The exact bound is

    13191532167719143650267611402265950439822726897440375786090651877701712531727837212407341245896254659641645108174120
    / 22325141137910937469302845051325554747624475885027159427701973876895881422692216912960435342902726388101774460789763.

The decrease from stage 48 is about 1.66324 × 10⁻¹⁴. The geometric content is that in any physical eight-face containing one of the ten high-scoring seven-facets, **at least 33 of its 84 transverse six-faces are ineligible and noncheap**, and at most three of the fourteen lateral seven-facets can have every six-facet eligible. The resulting positive fee at each high type is used in the asymptotic flag certificate. The unrestricted limiting value and the finite 683-edge decision remain open in this study. [Exact terminal](terminal.json) · [Independent computation](audit.json)

## The mean six-face price

The two special families of seven-faces are inherited with distinct roles. A *near* seven-face belongs to the three 288-edge types of low P₇. A *high* seven-face belongs to one of the ten explicit high-score types on the flag side of the proof. A six-face is *eligible* when it occurs inside one of the ten high types, *expensive* when it belongs to one of the three particular 120-edge six-facet types of a near graph, and *cheap* when P₆<400000000000000. Each near face has eight expensive facets and six cheap facets. Each expensive facet is ineligible and costs at least M=583326475086960. Write S=524802648499736 for the lower bound on P₆ outside the cheap set, and m=28743977400 for its universal lower bound. On eligible six-faces U let g(U)=A=3377249640394590/7, and elsewhere g(U)=P₆(U). Define F(H) as the sum of g on the fourteen six-facets of H. On an eight-face let Y be twice the sum of g over the 112 six-faces, equal to the sum of F on its sixteen seven-facets. [Definition and eligibility catalogue](../../phase48/high/README.md) · [Untrimmed expensive-root fine classification](../../phase19/transfer/README.md)

Write e(H) for the number of true expensive six-facets of H. An eligible six-face has at most one five-facet that could belong to a near seven-face. If H has an eligible six-facet, at most one of its expensive facets can be opposite it, with at most one other expensive facet meeting it in such a five-face. Thus e≥3 retains the full P₇(H), including the exact ordinary e=5,8 catalogue. For e=1 there can be at most three eligible facets, since each prescribed expensive facet has at most two possibly compatible five-faces and one opposite slot. For e=2 each eligible facet must be opposite one of the two, so there are at most two. Any cheap and eligible pair in H must be opposite, giving exactly one of each. For a positive number j of eligible facets the fee is at least jA+eM+(14−j−e)S without a cheap facet, and at least m+A+eM+(12−e)S with one. Comparing these numbers with the intact ordinary ledger gives the following floors, also valid when j=0. [Five-face compatibility count](../../phase48/high/independent.json) · [Ordinary-case ledger](../../phase19/geometry/final.json) · [Large e](../../phase19/transfer/many-5.json)

| e | F(H), ordinary seven-face |
|---:|---:|
| 0 | 6754499280789180 = 14A |
| 1 | 6777825755876136 |
| 2 | 6801152230963092 |
| 3 | 6824478706050054 |
| 4 | 6847805181137010 |
| 5 | 11358236476006326 |
| 8 | 17529431054534400 |

In a uniform eight-face write k for the number of near seven-facets, T for pairs of these meeting at an expensive six-face, and V for its count of expensive six-faces. Each near facet pays at least N=4770109643063136. Moreover Σe(H)=2V and V≥8k−T by counting distinct expensive facets incident to at least one near graph. For each feasible k,T and each total e of the remaining seven-facets, minimize the sum of the ordinary floors in the table by repeated addition of a finite row. Take the larger of this floor (including kN) and the archived physical bound for Y for that k,T. The resulting 356 rows satisfy, with B=2500000000000000,

    Y + B(k−T−V/64) ≥ 224A.                                      (1)

The only attaining row in this relaxation has k=T=V=0. The preceding proof at stage 48 used a uniform bound on the mean density of expensive faces. Here V is priced jointly with the new ordinary floors on the same physical eight-face. Rational table construction and witness (archive `phase50/high/reserve.py`) · [Result](checked.json)

For n≥8, condition on a uniform six-face and let f be the fraction of its n−6 extensions to a seven-face that are near. An expensive six-root has indicator I. Then E[If]=E[k]/28, E[V]=112 E[I], and

    E[T]=112 E[I(f²−f(1−f)/(n−7))].

Expanding (f−1/8)² gives E[T−k+V/64]≥−28/(n−7). Averaging (1) gives E[g]≥A−B/(8(n−7)). The incidence identities use the difference between sampling two distinct extension directions and drawing with replacement. Earlier two-axis identity (archive `phase19/stability/README.md`)

## A high graph pins incompatible extensions on 84 five-faces

Normalize one high seven-facet as the bottom of Q₈. Each of its 84 five-faces has a unique transverse six-face obtained by freeing the eighth coordinate. For each physical bottom five-face enumerate all possible sets of 32 vertical edges if that six-face is eligible. All eligible six-faces are restrictions of one of the ten high cubes. A rooted five-facet of such a restriction is obtained by freezing two axes of a high graph, choosing either of the two axes as the free sixth one, and choosing the fixed bits. All five-axis permutations and all 32 translations of the bottom are allowed, and the source catalogue contains both choices of the sixth bit. This exhausts the allowed vertical assignments. We keep the horizontal top five-face unrestricted.

Two bottom five-faces with no compatible vertical assignments on their common vertices cannot both extend to eligible transverse six-faces. The table gives the number of contradictory pairs, a lower bound on the number d of ineligible transverse six-faces, and an upper bound on the number of lateral seven-facets with every six-facet eligible. The order of high graphs is the published project ledger order, with full physical words in the receipt.

| High-type index | Incompatible pairs | d at least | Fully eligible lateral facets at most |
|---:|---:|---:|---:|
| 0 | 728 | 44 | 2 |
| 1 | 521 | 33 | 3 |
| 2 | 652 | 44 | 2 |
| 3 | 719 | 41 | 3 |
| 4 | 547 | 34 | 3 |
| 5 | 882 | 40 | 3 |
| 6 | 966 | 40 | 2 |
| 7 | 972 | 43 | 2 |
| 8 | 1032 | 44 | 2 |
| 9 | 976 | 46 | 3 |

For the middle column of bounds the receipt partitions the 84 positions into cliques of incompatible pairs. At most one member of a clique can be eligible. A fully eligible lateral seven-facet forces all twelve transverse six-faces along it to be eligible. For the last column we test this simultaneous requirement for every subset one larger than the displayed cap. All ten high types themselves have every six-facet eligible. Hence an eight-face has at most four high facets: five would require every high facet to have an opposite high partner, since each has at most three high lateral neighbours; an odd set cannot be closed under opposite pairing. Six or more exceed the individual neighbour cap. Every lateral seven-facet contains the eligible bottom six-facet and therefore cannot be near. With a high facet present we have k≤1, and if k=1 the near facet is opposite it and it is the only possible high facet. Domain enumeration (archive `phase50/high/images.cpp`) · [Certified clique partitions](cross.json) · Separate endpoint check (archive `phase50/high/audit.py`)

## Converting geometry into the stronger density bound

Fix a high bottom of type i, with its transverse lower bound dᵢ in the table. The 112 six-faces split into 14 bottom, 84 transverse, and 14 top positions. Every transverse six-face shares a five-face with an eligible bottom six-facet, so none is cheap. Each noneligible one therefore earns at least S, with at least M for each expensive one. On the opposite seven-facet let e* count expensive six-facets, and F* be its fee. In the presence of this high face,

    Y ≥ 224A + 2dᵢ(S−A) + 2(V−e*)(M−S) + 2(F*−14A).

We have 2(M−S)≥B/64, and for an ordinary top every row of the first table satisfies 2(F*−14A)≥Be*/64. Hence if k=0, the surplus over (1) is at least 2dᵢ(S−A). It may be shared by at most four high seven-facets. With k=1, T=0, e*=8 and F*≥N. This gives a surplus of at least 2dᵢ(S−A)+2(N−14A)+7B/8, all available to the one high facet. Give type i the local eight-face fee Dᵢ equal to the smaller of these two per-occurrence amounts. More precisely the first amount is divided by min(4,2 plus the type's lateral cap). If an eight-face has C high facets and k=0, then Dᵢ is at most its guaranteed surplus divided by C for every one of its high facets; the sum is bounded by the actual surplus. With no high facets use (1). Uniform averaging therefore gives, with H a uniform seven-face and hᵢ=Dᵢ/14,

    E[g] ≥ A + Σᵢ hᵢ Pr[H has type i] − B/(8(n−7)).

All hᵢ are positive, ranging from about 4.98988×10¹³ to 6.95560×10¹³. The proportional transfer factor is 16/224=1/14. Exact fees and terminal (archive `phase50/high/bonus.py`) · [Exact values for each physical label](terminal.json)

In the earlier asymptotic proof the four-face remainder was split into Lg plus a conditionally nonnegative excess, with L=2⁴⁰/600. We keep that split, all 140 weights, and the same paper archive. The lower inequality now contributes KLA plus KLhᵢ at a high graph of type i. The latter enters the denominator of the corresponding local ratio x/(t a+c+KLhᵢ). Its expectation cancels the identical term on the upper side. All 268 permitted masks at the ten high types are repriced, as are the unaltered ratio bounds for the other 182 above-floor seven-cube types. The complementary flag support is evaluated with the resulting new mixing coefficient and a positive denominator. The independent check physically recounts the 140 inputs from 878 raw four-words, checks all 163,840 mask candidates, and agrees on the reduced fraction. This computation uses the published seven-cube coverage theorem and inherited project price classifications. [Incoming conditional-square transfer](../../phase48/high/README.md) · [Independent receipt](audit.json)

## What the fold constraint alone permits

The 140 rooted occurrences in the ten high types yield 116 different six-face words in their original labels; their edge counts span 97 to 126. Two physical seven-faces on which F=14A have respectively (edges, occupied mixed folds, occupied parallel pairs)=(257,506,250) and (276,999,426), with denominators 448, 1,680 and 1,344. The new upper endpoint lies strictly between their densities. For both, let u=2p−1, b=a−u and β=698881/403200. The directly computed differences φ−u−βa² and b(1−b)−u² are strictly positive, and 0≤b<1/2. Both differences are concave in the averaged statistics, so all convex mixtures satisfy the two asymptotic moment tests. An isometry-invariant seven-face mixture with either the previous density or the new one thus pays exactly 14A in this one-face model. This is a realizability obstruction to deriving a strictly larger **root-free** fee from these two folded statistics and a one-face distribution alone. The eight-face contact argument above excludes simultaneous flat fees near an actual high facet. The mixture makes no claim of a high-dimensional square-free graph with that density. [Two words, statistics and exact margins](folded.json) · Fold inequalities and their scope (archive `phase49/stability/README.md`)

## Reproduction and provenance

Under Linux or WSL, run these commands from the directory containing phase50. The new physical and rational checks require Python, NumPy and g++ with C++20. The primary price ingredients and independent arithmetic also use the existing stage-48 dependencies and the archived author certificate.

~~~sh
python3 -B phase50/high/reserve.py
python3 -B phase50/high/cross.py
python3 -B phase50/high/bonus.py
python3 -B phase50/high/folded.py
python3 -B phase50/high/audit.py
~~~

The initial verified runs used approximately 0.06, 1.39, 3.29, 0.05 and 4.60 CPU seconds, respectively, with peak memory below 180,000 KiB. The endpoint audit builds a second domain table from vertex-pair isometries; fingerprints accelerate the lookup and every hit is checked for exact edge equality. It tests the recorded cliques and every forbidden set size of lateral seven-facets afresh. Its arithmetic path reuses the earlier independent score evaluator. Sampling the clique cover during discovery affects only its strength; validity follows by checking the clique edges. No new exhaustive author seven-cube classification was performed here.

Checked on 2 December 2026, Zhou et al. v2 (revised 29 November) reports the unrestricted asymptotic bound π<0.59088405 and the finite bounds 682≤ex(Q₈,C₄)≤683. The project’s later rational refinements above depend on their archive. Eriksson’s 30 November manuscript gives a separate certified numerical estimate 0.59913034565. [Zhou et al., v2](https://arxiv.org/abs/2611.27284v2) · [Author artifact release](https://github.com/zhelizhou/hypercube-c4/releases/tag/q8-asymptotic-artifacts-v0.1) · [Eriksson, v1](https://airr.science/papers/ARR-2026-4WCE218Y8P9ZMTG6/versions/v1/)

