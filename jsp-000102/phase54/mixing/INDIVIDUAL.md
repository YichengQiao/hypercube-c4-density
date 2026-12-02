# Pair-dependent predictors with private Walsh characters

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

Let each direction pair have its own function predicting the missing axis on three-edge squares. Other squares have zero error cost. For \(i<j\) let \(g_{ij}=+1\) when the axis **opposite** the prediction is \(i\), and \(-1\) otherwise. It ignores the active coordinates. Let \(L_{ij}\) contain its nonempty Walsh supports, for example all nonzero elements of the span of its parity queries. Let \(\epsilon\) be the mean probability of an error on a uniformly chosen physical square. Put
\[
h=\max_{i,S\ne\varnothing}|\{j\ne i:S\in L_{ij}\}|.
\]
With no rank bound, every square-free graph satisfies
\[
2p-1\le H_n/n+2\sqrt{h/n}+2\sqrt{\epsilon}.                                \tag{7}
\]
Perfect prediction at fixed excess requires one character to occur in a positive proportion of the pairs incident to one direction. If \(h=o(n)\), an asymptotic excess \(\delta\) requires limiting lower error at least \(\delta^2\).

Use the stage 53 corner inequality (archive `phase53/high/README.md`). For \(q\) opposite the prediction, \(W\le N_q+T_q\) and \(E T_q\) is the pair's error. As \(g_{ij}\) ignores both active coordinates, \(E N_q=p_i+p_j+E[g_{ij}(f_i-f_j)]\). The constant Walsh term in the latter inner product is at most \(|p_i-p_j|\). The nonconstant contribution from \(f_i\) is at most \(\sqrt{\sum_{S\in L_{ij}}\widehat f_i(S)^2}\) by Cauchy–Schwarz. On \(m\) axes of bias at least \(u\ge0\), their sum over \(j\ne i\) is bounded by \(\sqrt{(m-1)h p_i(1-p_i)}\), by the multiplicity definition and Parseval. Sum over both ends of all pairs and apply the direction-sign Gram inequality to obtain
\[
u+\frac{mu^2-1}{m-1}\le \overline{\epsilon}_I+\sqrt{h/(m-1)} .
\]
For the \(m\)-th largest positive bias retain the factor \((m-1)/m\), obtaining an upper bound \(1/m+\sqrt{h(m-1)}/m+\min\{1,n(n-1)\epsilon/m^2\}\). Sum over the positive ranks, using one at the first rank and integrating the truncated reciprocal squares as in the [main proof](README.md). This proves (7). A randomized algorithm obeys the same formula when \(L_{ij}\) contains the nonempty supports of its conditional expected sign.

The stage 42 parity-rank bound (archive `phase42/sunflower/README.md`) concerns descriptions of the edge selection functions. Here even arbitrarily complicated edges are allowed; the constraint is on predictors of a single square label. The unrestricted case of arbitrary high-reuse noncommon sketches remains open.
