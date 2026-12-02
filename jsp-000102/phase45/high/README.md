# Recovering unused four-face prices inside high-scoring seven-faces

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

For the limiting maximum density π of four-cycle-free cube subgraphs we obtain **π ≤ 0.590882363805890294**, rounded upward. The exact rational endpoint is 0.59088236380589029398140800545904091478… . Its difference from the phase-44 endpoint is 4.2732347980997479934… × 10⁻¹³. This calculation uses the completeness of Zhou et al.'s seven-face frontier and their bound on expected rooted charges. On 2 December 2026 the authors' v2 paper, revised 29 November, gives 0.59088405 as its asymptotic upper bound and [682,683] for the finite eight-cube extremum. The calculation here concerns the limit. [Exact fractions](transfer.json) · Previous endpoint (archive `phase44/high/vector.json`) · [Zhou et al. v2](https://arxiv.org/abs/2611.27284v2) · [Release and verification data](https://github.com/zhelizhou/hypercube-c4/releases/tag/q8-asymptotic-artifacts-v0.1)

## Two costs measured on the same seven-face

For a square-free four-face F, use the phase-15 nonnegative residual R(F), with 5R integral. Put L=2⁴⁰, C₄=80,000,000,000,000, and s₄=min(C₄,⌊5R/L⌋). Define the positive excess g(F)=(5R(F)−L C₄)₊/5. Pointwise R≥Ls₄/5+g. Below the cap this follows from flooring. Above it equality holds. In a seven-cube H there are 280 four-faces, each counted six times in the sum W₇ through chains of facets. Consequently E R ≥ (L/8400)E W₇ + E[(1/280)Σ g(F)] on every ambient graph of dimension at least seven. This is incidence averaging; no assumption on face independence enters the identity. The later six- and seven-dimensional prices, including the degree refinement in phase 41, lower-bound the W₇ term. The three-dimensional term reopened in phases 43 and 44 comes from the separate rooted and degree part of the phase-15 decomposition. In particular all those estimates still allow the displayed positive excess to be retained. Four-face residual and units (archive `phase16/lift/MANUSCRIPT.md`) · Degree and rooted decomposition (archive `phase17/formal/MANUSCRIPT.md`) · Price on W₇ (archive `phase23/high/README.md`) · Rooted residual accounting (archive `phase43/high/README.md`) · Final four-arm support (archive `phase44/high/README.md`)

Put B=69,853,532,380,292,814 and call H high when its archived rounded score Γ(H)>B. Let A(H)≥0 be the author's rooted charge. Let K=35/295147905179352825856 be the multiplier converting R into score units. On a high H retain

    c(H) = K/1400 · Σ_{F⊂H, dim F=4} (5R(F)−L C₄)₊ .

On every other H set c(H)=0. We evaluated every one of the 280 actual four-faces in each of the 192 high author representatives, or 53,760 incidences. Even the minimum c(H) is greater than 119,379. With the phase-36 slope t=214857537054849785117/214857537062028181504, compute

    ρ = max_{high H} (Γ(H)−B)/(t A(H)+c(H))
      = 109016971739439517994444556597933355362588557312
        /109016983252547773256994629776278156436433842607  < 1.

The maximum occurs at one representative. Each catalogue row gives the representative, Γ−B, A and c as integers or reduced fractions. For all physical seven-faces the ceiling-free score Γ* is at most B+ρ(tA+c). For high faces this follows from the displayed comparison and Γ*≤Γ. For low faces it follows from Γ*≤B and A≥0. This pointwise use of the raw score means that we can omit the earlier conditional ceiling discounts on the upper side. The old slope t is used as a fixed set of lower-payoff coefficients. All 192 rows (replay input `phase45/high/catalog.json`) · Seven-face slope (archive `phase36/high/README.md`)

## Combining with the average charge

Pass to a subsequence along which the finite face observables converge. Set D=1680·2⁴⁶, let p be its limiting density, and let v·u be the weighted sum of the three author four-face score excesses. Its summands are nonnegative in the limit. With the phase-12 notation, take S to be the recovered part of the root-price bound, consisting of λu₂ and the six nonnegative block terms. With I already divided by 32·2⁴⁶, the two starting inequalities are

    D(p+v·u) ≤ EΓ*,           EA ≤ I+sp−S .

For t as above the cumulative payoff estimate with the recovered tail retained reads

    Dv·u+tS ≥ K(C+Mp) + E c .                                    (1)

Indeed the affine price on W₇ and the independent three-/four-face charges produce K(C+Mp), and the four-face inequality above leaves E c in addition. The component-by-component, downward-rounded coefficients used in previous stages belong to the fixed t in (1). The coefficients C,M can be read off from their intercept/denominator, namely K C=B+tI−dU, K M=d−D+ts, with U the stage-44 endpoint and d its positive denominator. Here d equals the phase-43 denominator plus K·2⁵⁶ times the phase-44 four-face slope. The upstream local interpolation used the interval [0.590,0.591]. Densities below that interval already satisfy the asserted bound, and the inherited upper bound excludes densities above the interval. Payoff and coefficient rounding (archive `phase12/faceprice/MANUSCRIPT.md`) · Old denominator (archive `phase43/high/full.json`) · Phase-44 affine support and denominator update (archive `phase44/high/extensions.py`)

The pointwise upper bound gives Dp + Dv·u + ρtS ≤ B+ρt(I+sp)+ρE c. Write Dv·u+ρtS=ρ(Dv·u+tS)+(1−ρ)Dv·u. Applying (1) to the first summand cancels the two ρE c terms. Bounding the remaining v·u below by zero already yields

    p ≤ ((1−ρ)B+ρdU)/((1−ρ)D+ρd)
      = 0.5908823638060680543130329868… .

Thus the rescaling requires no recalculation on a changed coefficient grid. For the final endpoint use the stage-11 independent affine bound v·u ≥ v₀(a+12bp)/N for the original three kernels, where v₀=262033/262144. The constants a,b,N and all minimum-by-edge-count comparisons are in its replay. Let I₀=B−Dv₀a/N, d₀=D+12Dv₀b/N. The denominator d₀ is positive. Substitution gives

    π ≤ ((1−ρ)I₀+ρdU)/((1−ρ)d₀+ρd)
      = 0.59088236380589029398140800545904091478… .

The two parts of v·u have coefficients summing to one. The additional three-kernel charge applies only to the 1−ρ part. Both bounds and the unique high-score contact are independently reproduced. [Three-kernel support and normalization](../../phase11/transfer/optimized/README.md) · [Exact endpoint and grid-free comparison](transfer.json)

## Reproduction and scope

From the project root containing phase45, with the cumulative project inputs and the pinned asymptotic certificate, run under Linux or WSL:

~~~sh
python3 -B phase45/high/transfer.py
python3 -B phase45/high/independent.py
~~~

The first command compiles the phase-16 signed 128-bit four-face oracle in a temporary directory and evaluates the 2,820 distinct four-face words needed. Its measured cost was 2.714 CPU seconds including children, 7.473 seconds elapsed, with maximum resident set of a process 174,716 KiB. The second uses physical edge endpoints, reverses the local free axes and complements every local coordinate. It reconstructs the eight three-faces, the edge and vertex products, and the degree term using the independent Python tables with arbitrary-precision integer sums. It checks all 129,024 square tests on the 192 representatives and all 53,760 four-face entries aggregated by seven-face. Runtime after imports was 0.766 CPU seconds, 2.332 seconds elapsed, with 176,828 KiB peak resident memory. Both programs use Python 3 and the project's NumPy 2 dependencies; the first also uses a C++20 compiler. They compare all deterministic fields with the stored receipts. Primary verifier (archive `phase45/high/transfer.py`) · [Independent scorer](independent.py) · [Independent receipt](independent.json)

The author archive SHA-256 is d38818acdf55339ec975dd724c90c6fdfec9d15d6ae47f3c0b32935758e58e67. The two scoring programs use the same upstream witnesses and the same catalogue as data. This stage independently verifies their geometric restriction, all high-orbit tail charges, the maximum ratio, and the final rational combination. Catalogue completeness, global validity of the author's mean price, and prior certificates for the clipped residual are inherited. These are distinct from the calculations re-executed here. [Upstream completeness and local replay scope](../../phase11/latest/README.md)
