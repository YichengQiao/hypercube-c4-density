# Partial replay of the Zhou v2 asymptotic certificate

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

The checked repository commit is `47fa353234ddb9adeab83dd91abbae16e649a52b`, dated 2026-11-29 12:35:29 UTC. The author release gives the exact upper bound

\[
\pi\le\frac{1343679757496581533352481684378126094658341227}{2274015964536436467441097889738480438361456640}<0.59088405.
\]

This supersedes the 18 November `0.591045631464114…` figure. On 1 December Beijing time we obtained the 123,295,648-byte release archive and verified `SHA-256 d38818acdf55339ec975dd724c90c6fdfec9d15d6ae47f3c0b32935758e58e67`. Its inner `parent.zip` has digest `91256d36e67fda027ecac014a3f1006fa352300fbe3e0b5f0a493633e57ec3dd`. The local file is `.cache/asymptotic-certificate.zip`. The associated release sources were checked against their Git blob IDs. [Versioned source](https://github.com/zhelizhou/hypercube-c4/tree/47fa353234ddb9adeab83dd91abbae16e649a52b/asymptotic) · [Author release](https://github.com/zhelizhou/hypercube-c4/releases/tag/q8-asymptotic-artifacts-v0.1) · [Download receipt](download-receipt.json)

**Locally replayed.** A freshly compiled copy of the author's seven-cube scorer checked square-freeness for every one of the 194 supplied masks and recomputed its integer `Γ` from 84 explicit five-faces and the deposited lookup tables. The input score fields were zero. All 194 outputs matched. This run used 0.44 parent and 1.69 child CPU seconds, 4.38 wall seconds including compilation, and 208,252 KiB peak child memory. All three four-face matrices, their three factor files, the COP terms and the cubic terms were byte-identical to the eight earlier inputs used in our Gram corrections. Scorer wrapper (archive `phase11/latest/check_scores.py`) · [Receipt and input hashes](scores-replay.json)

**Independently reconstructed.** `check_charges.py` labels faces using endpoint pairs, constructs all isometric frames of each active root, scans 179,256 three-, four-, and five-dimensional subfaces of the 194 graphs, minimizes simultaneously transported extension letters and applies all 1,305 positive pattern weights plus 50 direct four-face fees. For each graph the resulting rational charge `A` equalled the deposit exactly. Each of the 194 pointwise inequalities `Γ≤B+tA` passed, with one equality. The list has 192 graphs at or above the integer threshold and two below it. The check also reproduced both transfer fractions, using the published intercept for the refined one. Runtime was 1.86 CPU seconds. Independent checker (archive `phase11/latest/check_charges.py`) · [Receipt](charges-replay.json)

A separate small count decomposes a four-cube into two square-free `Q₃` layers and a joining vertex set independent in their common edge set. It gave 1,226,436,381 labeled square-free `Q₄` graphs. Three threshold inequalities from Appendix C.2 had strict integer margins `2197796024680`, `2364389804371` and `101888306934`. Taking the published exterior sum, nearest upward division by 10 gives `V₅=86291393953281464386203777082`; the upward rounding of `(11U₅+V₅)/12` gives `I=86291393953281818071958295771`. This does not regenerate the exterior sum or the six-face price scan. Arithmetic checker (archive `phase11/latest/check_arithmetic.py`) · [Receipt](arithmetic-replay.json)

**Inputs still supplied by the authors.** The seven-dimensional completeness computation, local price envelope, reconstruction of the rounded score tables, all compatibility catalogues and full exterior incidence computation remain upstream dependencies. In particular a verified list of 194 valid scores does not establish that no high score is missing. The deposited frontier audit reports 2,592,200 starting boards and 1,293,460,712 search nodes. The published `flags` and `delta` entry points also rebuild the local price on 3,212,821 four-face orbits. We ran the low-cost scoring and rooted-charge parts above. No complete `flags`, `delta`, `tail`, `seven` or `all` job was launched. The author estimates several hours and several GB for `all`. [Official modes](https://raw.githubusercontent.com/zhelizhou/hypercube-c4/47fa353234ddb9adeab83dd91abbae16e649a52b/asymptotic/README.md)

## How a four-face positive remainder transfers

Appendix C.1 and `change_unary.cpp`, `refscore.cpp`, `rare_scorer.hpp`, and `rarevalue7.cpp` in `parent.zip` yield the three effective coefficients of the original four-face scores. Write `θ=9604666/1073741824`, `b=68033/1048576`, and `d=444/1048576`. The coefficients of `f₀,f₁,f₂` and the raw density are `(1−b−d)(1−θ)`, `(1−b−d)θ`, `b`, and `d`. They sum to one. The raw term `e(J)·2^43` equals `10S` times the density of a five-face `J`, where `S=2^46`. Each seven-cube contributes twice its 84 five-faces, each with ten four-facets, whence `D=1680S`. Positive terms in the two extension Gram systems may be retained in expectation in the usual independent-direction limit. Subtracted squared differences in the first system are rounded downward and the mixed unary terms are rounded upward. [Appendix C.1](https://github.com/zhelizhou/hypercube-c4/blob/47fa353234ddb9adeab83dd91abbae16e649a52b/paper/hypercube-c4.pdf) · [Component and scale checks](scores-replay.json)

Suppose the independent four-face calculation yields `EΓ/D ≥ p+L(p)` in the density limit, taking `L` only from the lower bound on `Γ`. Invoke the author's pointwise `Γ≤B+tA` with `t≥0` and the complete, unaltered charge estimate `EA≤I/(32S)+s p`. Combining these gives

\[
(D-ts)p + D\,L(p)\le B+\frac{tI}{32S}.
\]

For affine `L(p)=c+mp`, the resulting ratio has numerator `B+tI/(32S)−Dc` and denominator `D−ts+Dm`, provided that denominator is positive. Both inequalities apply to the same graph sequence without any independence assumption between `A` and `Γ`. The mean-charge certificate is used once in its original form. Transferring an old numerical bound instead of its three separate score improvements would lose the required new mixture coefficients.

## Replay commands

Use Python 3.12 or later. The score wrapper uses Linux/WSL and `g++` with C++20 and OpenMP. Downloads go under `.cache/`. The scorer compiles and runs in a temporary directory. The other two verifiers use the Python standard library.

```text
python -B fetch.py
python -B check_charges.py
python -B check_arithmetic.py
wsl.exe -- python3 -B check_scores.py
```
