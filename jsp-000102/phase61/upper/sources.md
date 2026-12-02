# Public status and source pins

Checked at 05:02 China Standard Time on 3 December 2026 (21:02 UTC on 2 December). The arXiv abstract and the author repository both report $682\leq\operatorname{ex}(Q_8,C_4)\leq683$. The exact-value and witness searches did not locate a public 683-edge construction or an unrestricted 682 upper certificate in the sources below. This is a dated literature and repository search.

| Primary source | Version verified | What it supplies |
|---|---|---|
| [Zhou, Ma, Yang, Ren, Yang and Li](https://arxiv.org/abs/2611.27284v2) | arXiv:2611.27284v2, submitted 29 November 2026 at 12:49:56 UTC. First version 20 November at 08:23:31 UTC. | Q7 exact 304, Q8 interval [682,683], separate asymptotic bound. |
| [Authors' Q8 repository](https://github.com/zhelizhou/hypercube-c4/tree/47fa353234ddb9adeab83dd91abbae16e649a52b/q8) | Default head `47fa353234ddb9adeab83dd91abbae16e649a52b`, 29 November 12:35:29 UTC. [Artifact release](https://github.com/zhelizhou/hypercube-c4/releases/tag/q8-asymptotic-artifacts-v0.1), published 28 November at 19:22:33 UTC. | Exact rational combination, local four-cube oracle and six-cube proof traces. |
| [MathRSI v6 archive](https://github.com/lisresearchgroup/math-rsi/tree/6171bf703c008e99ca4cb6e9f856a44fde6c3214/plugins/hypercube-extremal/archive/q8-683) | Annotated tag `336ded93ce01b328fc604f67d8fe67e6aa94bd77` peels to `6171bf703c008e99ca4cb6e9f856a44fde6c3214`. Repository default head `8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d`, 1 December 18:09:46 UTC. | Earlier public Theorem B upper-683 archive. The later authors' release provides the complete raw inputs used in the previous stage-9 replay. |
| [Minamoto's physical edge list](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json) | Pinned witness commit `918025df85b509c4311675e0d1ba65f26f23d98d`, file SHA-256 `edb710f7fb007d703cf6154966ffd2b615907097433945ebfa8701fa1239e70d`. Default head `b94577fd5e06e62e1c6895b7e4d2b0abeaea411b`, 27 August 06:48:03 UTC. | A physical graph attaining the lower endpoint. See [the paper](https://arxiv.org/abs/2603.29127v5) for the odd-square optimum and the earlier fully frustrated physics result. |
| [we-star Q8 record](https://github.com/mizopl/we-star/tree/bd3eea6a340a911c9c34b946e6c2e05a6184f165/solutions/q8-c4-extremal-forcing) | Latest commit touching this solution `bd3eea6a340a911c9c34b946e6c2e05a6184f165`, 30 November 22:41:40 UTC. Repository head `bdfb39eefa52bc93cf2f25441d4d4124d43065b1`, 2 December 17:59:55 UTC. | Local forcing and 682 witnesses. The solution explicitly retains the open interval. |

The authors' proof extends an alleged graph above 683 to a maximal graph, bounds its edge count by 688 using a six-face star theorem, and lists 645 admissible single-side degree profiles at sizes 684–688. On this domain the signed combination of three measures separates by a positive rational margin. The measures are the four-face distribution, the two vertex-parity-side degree profiles, and the oriented neighbourhood of an ambient edge. For the latter each of seven parallel-square neighbours contributes a three-bit pattern. Maximality forces a three-edge blocker at every absent root. An actual 683-edge graph would also be maximal, but its degree columns are outside that original range. This stage uses the previously extended endpoint bounds and a new four-face averaging inequality; it does not substitute 683 into the published separation margin.

The prior stage-9 run rebuilt 27 physical six-face CNFs and replayed 4,578,141 RUP additions, reconstructed the matrix and linear query, and repeated the four-face maximum over 13,150,453 marked completions. Its Q6 trace run used 496.82 child CPU seconds. Our present replay reruns only the complete four-face maximization, recording the new conditional tables; the six-face reduction, its earlier verification, and the author's mathematical interpretation of the inequalities are dependencies. [Stage-9 records](prior/README.md)

The files with official GitHub source/archive provenance are the [independent oracle](https://github.com/zhelizhou/hypercube-c4/blob/47fa353234ddb9adeab83dd91abbae16e649a52b/q8/tools/finite8_full_oracle_independent/independent_q4.cpp) and the two rounded score inputs in [the certificate directory](https://github.com/zhelizhou/hypercube-c4/tree/47fa353234ddb9adeab83dd91abbae16e649a52b/q8/certificate). Their SHA-256 digests in the order oracle, matrix, linear are

~~~text
df2cc05dd8f96ef7d9497d57ee01106e8cb4eed10dff173749a16f48f2b53211
1a909bcc59b9ff22c679fc0d2c0ffed6e6a145e83688053793319e746feee372
1c2c16f76a493f9b171a145d7748b7993b1e092a5716524f43f9d6ef03c02506
~~~

