# Distance-two mixing of triple labels in a square-free hypercube

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

A coordinate square has one of three coarse labels: unmarked if it has at most two edges, or the axis of its unique missing edge if it has three. For a uniformly random pair of parallel squares at outside-address distance two, let \(B\) be the probability that both are marked and their missing axes differ. Let \(C\) be the probability that exactly one is marked. Thus \(B+C\) is the probability their coarse labels differ. This differs deliberately from distinguishing the two possible missing sides on each axis. A coarse-axis disagreement is also a disagreement of the actual physical sides.

**Theorem 1.** For every square-free \(G\subseteq Q_n\) of density \(p\) and every \(16\le k\le n\),
\[
 B+C\ \ge\ \frac{(2p-1-3/\sqrt k)_+^2}{k-2}.                              \tag{1}
\]
In particular, if \(p\ge1/2+\delta\), \(0<\delta\le1/4\), and \(n\ge\lceil9/\delta^2\rceil\), then \(B+C\ge\delta^4/9\). If \(B=0\), the indicator of *having three edges*, averaged over direction pairs, must therefore change with constant probability under a uniform two-coordinate flip. No edge-maximality is assumed.

### A local spectral estimate

Fix a pair in a \(k\)-cube, and one parity class of its \(d=k-2\) outside coordinates. Write \(a\) for the smaller of the two fractions having the two different missing-axis labels, counting all addresses in that parity in the denominator. Let \(A\) be this smaller set. The uniform walk \(P\) on the parity class flips two distinct coordinates. A character of support size \(t\) has eigenvalue
\[
1-\frac{4t(d-t)}{d(d-1)} .
\]
Indeed, precisely \(t(d-t)\) unordered flips reverse the sign. On a fixed parity class complementary characters differ only by a constant factor. Taking one representative per complementary pair gives an orthogonal basis, since the only masks constant on the parity subgroup are empty and full. For a nonconstant character, \(t(d-t)\ge d-1\), giving the spectral gap \(4/d\). This proof applies also to \(d=2\).

Let \(q\) be the conditional probability that the two coarse labels differ. By symmetry of the walk the one-way probability of exiting \(A\) is at most \(q/2\). Its spectral lower bound is \((4/d)a(1-a)\). Since \(a\le1/2\), it follows that \(a\le d q/4\). Averaging over parities and direction pairs gives
\[
 \mu\le (k-2)(B_k+C_k)/4,                                                   \tag{2}
\]
where \(\mu\) is the average minimum error of a parity-only predictor of the missing axis on a three-edge square. The factor \(d/4\) is sharp even for physical square-free graphs: keep edges only in one pair of axes, mark every such square, and choose its missing axis by one outside bit. The probability of changing axes on that pair is exactly \(2/d\) and the two labels each have mass \(1/2\) in both parities.

### Averaging the direction biases

Use the corner count and Walsh orthogonality of the stage 53 missing-axis lemma (archive `phase53/high/README.md`), equation (2) there. For the \(r\)-th largest positive directional bias \(u_r=2p_r-1\), apply it to the \(r\) largest biases. The average unavoidable error of their pairs is at most \(\binom{k}{2}\mu/\binom r2\). Thus, when \(r\ge2\),
\[
 u_r\le \frac1r+\frac{\sqrt{r-1}}r+
               \min\{1,k(k-1)\mu/r^2\}.                                     \tag{3}
\]
If \(ru_r\le1\) this holds at once. Otherwise write \(u_r+(ru_r^2-1)/(r-1)=(1+u_r)(ru_r-1)/(r-1)\), drop the factor \(1+u_r\) from this positive quantity, and use \(u_r\le1\) to truncate the error term. The first bias is at most one.

Put \(A=\sqrt{k(k-1)\mu}\). The sum of \(\min(1,A^2/r^2)\) over \(r\ge1\) is at most the integral of the same decreasing function on \([0,\infty)\), namely \(2A\). For \(k\ge16\), \(H_k\le1+\log k\le\sqrt k\), and the sum of \(\sqrt{r-1}/r\) for \(2\le r\le k\) is at most \(2\sqrt k\). Sum (3), dropping all negative direction biases. For a fixed \(k\)-cube, \(2p_k-1\le3/\sqrt k+2\sqrt\mu\). Sample a uniform coordinate \(k\)-face of \(Q_n\). Its expected density is \(p\); a uniform distance-two placement in it is uniform in \(Q_n\). By (2) and concavity of the square root,
\[
2p-1\le3/\sqrt k+\sqrt{(k-2)(B+C)} .
\]
This proves (1). Taking \(k=\lceil9/\delta^2\rceil\) gives \(3/\sqrt k\le\delta\) and \(k-2<9/\delta^2\).

### Consequences for predictions and Fourier mass

An algorithm knows the direction pair and the parity of its outside address. It predicts only whether a square has exactly three edges; it need not predict the missing axis. Let its error on all squares be \(\epsilon\), and its mean number of raw outside-bit probes be \(R\), averaging also over any independent random seed. Couple two runs using the same seed and a uniformly random distance-two flip. The parity oracle is unchanged. Unless the original query path meets one of the two changed bits, the predictions agree. A union bound gives \(C\le2\epsilon+2R/(n-2)\). Thus in the range of Theorem 1,
\[
 B+2\epsilon+2R/(n-2)\ge\delta^4/9 .                                       \tag{4}
\]
This directly forces positive-frequency distance-two disagreements when the triple indicator is approximated with vanishing error and sublinear raw queries.

For the true triple indicator \(g_{ij}\) on \(d=n-2\) address bits, normalized Walsh expansion gives exactly
\[
 C=\frac8{d(d-1)}E_{ij}\sum_S |S|(d-|S|)\widehat g_{ij}(S)^2 .
\]
For \(0<\alpha<1/2\), the mean squared coefficient mass on \(\alpha d\le|S|\le(1-\alpha)d\) is at least \((d-1)C/(2d)-\alpha\): the nonconstant mass of each Boolean indicator is at most \(1/4\), and \(|S|(d-|S|)\le\alpha d^2\) on the two tails. Therefore a hypothetical positive-excess graph with \(B=o(1)\) carries a positive mass in a linear frequency band. Under no \(3+3\), \(B=0\); the missing-side positions may be distinguished in the exclusion without weakening this consequence.

### A common linear sketch can reveal only triple presence

Fix a binary matrix with one column per coordinate. Each direction pair can use its own arbitrary Boolean decoder of the sketch of the outside address (the two active bits are omitted). Free total parity may also be supplied. Let \(K\) be the number of distinct columns, with nonzero class sizes \(m_c\). The decoders, and the graph, may depend on \(n\).

**Exact bound.** If the missing axis on each marked square can be predicted exactly by such a decoder, or if the *presence of a mark* can be predicted exactly and \(B=0\), then
\[
p\le \tfrac12+\frac1{2n}\sum_c (H_{m_c}+2\sqrt{m_c})
   \le \tfrac12+2\sqrt{K/n}.                                                 \tag{5}
\]
Indeed, freeze the coordinates outside one column class. For any active pair in that class the sketch is a constant plus its column times the outside parity of the free face. In the first case it gives a parity-only label prediction. In the second, every parity class on that face has either all its squares marked or none. Within a marked parity class the distance-two graph is connected. The prohibition \(B=0\) makes the missing axis constant there. Thus the previous stage's zero-error parity estimate applies on every such coordinate face. Its displayed bound also holds trivially for class sizes one and two. Average the densities over frozen addresses and then over direction classes. Finally \(H_s\le2\sqrt s\) and \(\sum_c\sqrt{m_c}\le\sqrt{nK}\). An excess \(\delta\) under these hypotheses requires at least \(\delta^2n/4\) distinct columns. A rank-\(r\) sketch has at most \(2^r\) types.

**Robust distance-two bound.** With \(K\) bounded, allow vanishingly few raw address probes relative to dimension on average, and let \(\epsilon_n\) denote the triple-presence prediction error on uniform squares. If \(\liminf p_n\ge1/2+\delta\) then
\[
  \liminf_n (B_n+2\epsilon_n)\ \ge\ \delta^4/(9K^3).                         \tag{6}
\]
To prove this, pass along a subsequence realizing the lower limit and then take limits of the finitely many class proportions \(\alpha_c=m_c/n\), their directional densities, and their conditional error and conflict probabilities. Discard classes with \(\alpha_c=0\). Write \(\delta_c\) for the positive part of the limiting mean directional density in class \(c\) minus \(1/2\). Condition a uniform random square and a random two-coordinate flip to have all their axes in this class, freezing all other bits. After freezing, one may give the frozen address to the predictor. Its sketch is known from the free parity. Its expected probe cost on pairs in this class is \(o(n)=o(m_c)\) since the class-pair event has asymptotic probability \(\alpha_c^2>0\). The proof of (1) and (4) applies also after *averaging over the frozen address*, by the same concavity step. We obtain \(B_c+2\epsilon_c\ge\delta_c^4/9\) in the limit (apply with any smaller positive excess and take its supremum). Here \(\epsilon_c\) conditions only the first two axes and \(B_c\) all four distinct axes. The original pair and four-axis sampling weights tend to \(\alpha_c^2,\alpha_c^4\), respectively. Since \(\alpha_c^2\ge\alpha_c^4\),
\[
\liminf(B_n+2\epsilon_n)\ge \tfrac19\sum_c(\alpha_c\delta_c)^4
  \ge \tfrac1{9K^3}\left(\sum_c\alpha_c\delta_c\right)^4
  \ge \delta^4/(9K^3).
\]
If the predictor instead outputs the missing axis and its error tends to zero on all squares (only mistakes on triples are charged), the stage 53 query theorem applied in each positive-proportion class directly gives the half-density upper limit, without assuming \(B_n=o(1)\).

### An obstruction at a vanishing positive excess

Designate two special axes \(i,j\), and set \(d=n-2\). Every edge on an ordinary axis is occupied exactly when its lower endpoint has even *global* Hamming weight. Within the special \(ij\)-square at outside weight \(w\), put three edges with a fixed missing \(i\)-side if \(w\le L\), three with a fixed missing \(j\)-side if \(w\ge U\), and two edges if \(L<w<U\). Require \(U-L\ge3\).

Every square on two ordinary axes has two edges. Every mixed square has exactly one ordinary side; its two special sides can be arbitrary. If marked, its precise missing ordinary side is determined by the parity of the entire address, so across any even translation its label cannot change. Only the special orientation can have different labels on the same parity, and any such addresses are at distance at least \(U-L\). This proves physical square-freeness and excludes every four-way \(3+3\) at distance two. If \(t=\Pr(w\le L\text{ or }w\ge U)\), the outside planes average \(2+t\) edges on the two special axes, and all ordinary axes are balanced. Hence the exact density is \(1/2+t/(2n)\).

Choose centered thresholds a distance \(g_n\) apart, with \(g_n\to\infty\) and \(g_n=o(\sqrt n)\). Each of the two labelled regions has density tending to \(1/2\) on either parity slice: the maximum binomial atom is \(O(1/\sqrt d)\), and the alternating partial binomial sum through \(w=L\) equals \((-1)^L\binom{d-1}L\). Thus \(t\to1\). This gives actual density \(1/2+(1-o(1))/(2n)\) while the minimum even distance between any distinct physical missing-side labels tends to infinity. Taking a fixed gap of three instead gives minimum even distance four when the two thresholds are interior. A strict finite excess alone cannot force a distance-two conflict. The construction leaves open the case of a fixed positive excess with no prediction assumption and \(B=0\).

[Finite physical checks, spectrum and Lean scope](REPLAY.md) · [Independent characters for pair-dependent predictors](INDIVIDUAL.md) · Preceding bounded-even-distance theorem (archive `phase53/transverse/README.md`)
