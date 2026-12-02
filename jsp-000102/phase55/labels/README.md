# Perpendicular missing edges on parallel three-edge squares

Choose a uniform coordinate square, then flip two distinct coordinates outside its plane. Write \(b_2(G)\) for the probability that both squares have three edges and the two missing edges have different coordinate directions. Choosing unordered pairs of squares gives the same probability. A pair with parallel missing edges on opposite sides contributes zero. A pair containing a square with fewer than three edges also contributes zero.

**Theorem.** Let \(G_n\subseteq Q_n\) be square-free, with edge density \(p_n\). Then
\[
 \limsup_{n\to\infty}(p_n-\lambda b_2(G_n))\le c,\qquad
 c=\frac{40257983373720371800834462929651832}{68132443398531197284059054040970985},\quad
 \lambda=\frac{35603724585800067781467150745600}{33092901079286581537971540534185907}.
\]
Here \(c=0.59087831531649216436\ldots\) and \(\lambda=0.00107587196723846777\ldots\). For sequences with \(\liminf p_n\ge0.59088\), the lower limit of \(b_2(G_n)\) is at least \(0.0015658773154577634\ldots\). If \(b_2(G_n)\to0\), the limiting upper density is at most \(c\). For densities between \(1/2\) and \(c\), this inequality alone allows zero conflicts. The phase-54 density inequality in that range charges the sum of this probability and the probability of a change in three-edge status. [Exact prices](checked.json) · [Previous three-label inequality](../../phase54/mixing/README.md)

## Pointwise seven-face price

Use Zhou et al.'s rounded integer score \(\Gamma(H)\) on a square-free seven-cube, cutoff \(B_0=69\,853\,532\,380\,292\,814\) and scale \(D=1680\cdot2^{46}\). Lemma 6.1 of the authors' v2 manuscript gives a complete catalogue of 192 isometry types with \(\Gamma>B_0\). The previous local replay recomputed all deposited raw scores and accepted catalogue completeness from the author. The appendix gives \(D(p+v\cdot u)\le \mathbb E\Gamma_*\le\mathbb E\Gamma\) in the limit, where \(v\cdot u\) is the weighted sum of three four-face score excesses. [Pinned manuscript and verification material](https://github.com/zhelizhou/hypercube-c4/tree/47fa353234ddb9adeab83dd91abbae16e649a52b/asymptotic) · [Author-score replay and scope](../../phase11/latest/README.md) · [Local transfer notation](../../phase45/high/README.md)

For each catalogue representative \(H\), let \(k(H)\) count its conflicting placements. There are \(3360=21\cdot32\cdot10/2\) unordered placements. Two physical programs find \(66\le k(H)\le816\) on the high catalogue. One groups squares by direction and compares the missing directions of all marked addresses at Hamming distance two. The other chooses the two plane directions and the two flip directions first, then intersects the physical bitmap with four two-edge masks. Each location has at most three selected sides. Positive and negative examples distinguish different missing axes from parallel missing sides. [192 rows](seven.json) · [Independent enumeration](independent.py)

Put
\[
 L=\max_{H\ {\rm high}}(\Gamma(H)-B_0)3360/k(H)
   =D\frac{1930081777225}{1794402976530432}.
\]
The unique maximizing row, indexed from zero, is 9. It has 248 three-edge squares, 102 conflicting pairs, and score excess \(3\,860\,163\,554\,450\). Every physical seven-face satisfies \(\Gamma(H)\le B_0+L\,k(H)/3360\). Below the catalogue cutoff the right side is at least \(B_0\). In every dimension at least seven, sampling a uniform seven-face and then a uniform placement there gives each ambient placement the same probability. This follows either from coordinate symmetries or by extending its four supporting axes in \(\binom{n-4}{3}\) ways.

The previously verified three-face support is \(v\cdot u\ge w(a+12sp)/N\) in the limit, with \(w=262033/262144\). A random three-face has mean \(12p\) edges. Substitution gives \((D+12Dws/N)p\le B_0-Dwa/N+L b_2\). The denominator is positive. The independent verifier checks the support on every edge-count row and evaluates the fractions displayed above. Apply this argument along convergent subsequences of the bounded finite-face statistics to obtain the stated limsup. We use the Q3 support once and do not spend the rooted author charge. The result supplies a restricted asymptotic bound and a density-dependent event frequency. It supplies no new unrestricted bound on the Turán density. [Three-face lower support](../../phase11/transfer/optimized/README.md) · [Rational terminal](checked.json)

## Finite graphs

For every \(n\ge7\), the raw-score collision estimate gives
\[
 p_n\le B_0/D+(L/D)b_2(G_n)+E(n),\quad
 E(n)=\frac{F}{n-3}+\frac{V(4n-6)+A(3n-5)}{(n-2)(n-3)}
       +\frac{T}{n-4}.
\]
The four nonnegative rational constants are the published-input finite estimates replayed in phase 32. Its proof bounds \(p_n-\mathbb E\Gamma/D\) directly before replacing \(\Gamma\) by a constant. We instead insert the physical affine price above. This finite inequality uses the raw cutoff and slope, without a convergence-rate assumption on the stronger three-face support. For \(p_n\ge0.591\), dimension \(n\ge39,252\) forces a conflicting pair. At \(p_n\ge0.5909\), dimension \(n\ge509,509\) forces \(b_2>0.01\). The cutoffs concern this inequality. The exact values on both sides of each crossing and three further examples can be replayed from the receipt. [Finite error proof](../../phase32/finite_audit/README.md) · [Finite calculations](finite.json)

## A limitation of rescaling the four-face certificate

For comparison, keep the original four-dimensional flag kernel \(J\) from the archived 0.59124 certificate. For \(t\ge0\), reprice it as \(e/32+t(J-e/32)\). We scanned the 3,212,821 four-face representatives and recorded the maximum score at each joint edge/conflict count. Optimizing \(t\) over the zero-conflict rows gives \(0.5912405942052217\ldots\), above the seven-face result. At the optimum the zero-conflict 12-edge and 24-edge rows are both tight, with converted axis-major masks 673720446 and 3186065115. These two physical rows obstruct an improvement of the intercept by scalar rescaling of this one kernel. The checker reproduces the author's full score summary and independently decodes every maximizer's edge and conflict counts. Other flag kernels and non-scalar reweightings remain available. [Four-face profiles](four.json) · [Four-face repricing code](four.py)

## Reproduction

In this directory run under Linux or WSL `python3 -B replay.py`. The standard-library default recomputes the entire seven-face pricing experiment, its independent physical enumeration, and the finite rational thresholds. With `--four` it also compiles a temporary copy of the archived C++20 flag checker and rescans the Q4 orbit file. Production measurements were 0.114 CPU seconds for the first seven-face count, 0.272 CPU seconds for the independent count and Q3 endpoint, and 4.764 CPU seconds including compilation for the optional four-face scan (181,272 KiB peak child RSS). The two seven-face passes checked the input with SHA-256 `13c47c40c236bb62a9856209bf0b8f210d1e5626a80d28c022d138345fbb8043`. The highest-price catalogue's completeness, the four-face matrix decompositions and the inherited finite collision estimates are specified dependencies. This stage's enumeration and rational comparisons were checked in Python and C++. 

