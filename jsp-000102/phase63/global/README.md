# Three full vertices on one parity side of the eight-cube

**Theorem.** Let a square-free subgraph of the binary eight-cube have 683 edges. If a parity side contains three vertices of degree eight, its complete degree distribution is one of

| Degree 4 | Degree 5 | Degree 6 | Degree 8 | Restriction |
|---:|---:|---:|---:|---|
| 0 | 91 | 34 | 3 | Pair distances are `444`, `446`, `448` or `466` |
| 1 | 89 | 35 | 3 | All pair distances equal four |

The hypothesis makes no assumption on the direction counts or on distance to an odd-square graph. The earlier full-vertex bound applies to both parity sides together. This result restricts the case in which all three lie on the same side. Existence of either row in a 683-edge graph remains open. [Previous bound](../../phase62/global/README.md)

## An integer price for full vertices in a signed six-face

In one fixed parity side of a six-face let $S$ be the number of three-edge stars, $L$ the number of vertices of local degree at most two, and $c$ the number of locally full vertices. The upstream inequality is $4S+2c\le632+5L$. At degrees $0,\ldots,6$, the value of $\binom d3+1_{d\le2}-1_{d=6}$ equals $1,1,1,1,4,10,19$. Adding over 32 vertices gives $S+L\equiv32+c\pmod 3$. Together these imply
$$
       2S+c+3(c\bmod2)\le316+4L.
$$
For $L\ge2$ this follows even after adding 3 to half of the upstream bound. For $L=0,1$, use $2S+c\equiv1-2L\pmod3$ and $2S+c\equiv c\pmod2$. In particular, at $L=1$ and even $c$ the right-hand side can be reduced by another six. [Original six-face statement](https://github.com/zhelizhou/hypercube-c4/blob/47fa353234ddb9adeab83dd91abbae16e649a52b/q8/proof/six-face-bound.md) · [Prior native replays](../../phase61/upper/prior/q6.json)

If the face contains $k$ globally full vertices on the chosen side, $k\le c$, giving $k\bmod2\le(c\bmod2)+c-k$. Write $O$ for the number of signed six-faces containing an odd number of those **globally** full vertices. Sum over the 112 six-faces. Each vertex of degree $d$ contributes $10\binom d3$ to the sum of $S$, $\ell_d=\sum_{j=0}^2\binom dj\binom{8-d}{6-j}$ to the sum of $L$, and $\binom d6$ to the sum of $c$. A globally full vertex appears in 28 faces. If $n_d$ is the physical side histogram, subtracting $198\sum d n_d$ and adding $790\sum n_d$ gives
$$
  \sum_{d=0}^8 (678,480,282,144,54,0,0,90,354)_d n_d+3O\le1278. \tag{1}
$$
For arbitrary edge count $e$ the right side is $136512-198e$. This version gives physical positive controls at sizes below 683. The statement at 683, including signed-face and degree reindexing, is checked by `Parity63.graphPrice`. [Lean source](Parity63.lean)

## Distances and the exceptional four-star

Same-side distinct full vertices have even cube distance at least four: distance two would complete their common square. With three such vertices, classify each coordinate according to whether its three bits all agree or which vertex has a different bit. Let $a,b,c$ count the three nonconstant types. The pair distances are $a+b,a+c,b+c$. For a pair of fixed coordinates, exactly one of its four six-faces contains an odd number of roots unless those coordinates have distinct nonconstant types. In that case three faces do. Thus $O=28+2(ab+ac+bc)$. The four possible sorted distance triples are $444,446,448,466$, with $O=52,58,60,68$. For two same-side roots at distance $4,6,8$, direct counting gives $O=44,54,56$.

Three full vertices cost 1062 in $1$, leaving at most $1278-1062-3(52)=60$. A degree at most three or exactly seven exceeds this allowance. A degree-four vertex costs 54, can occur at most once, and requires $O\le54$, hence distances $444$. The two rows in the theorem follow from 128 vertices and degree sum 683. `Triple63.threeFullCount` takes the actual count of full vertices and proves the exclusions, the bound on degree four, and equidistance if degree four occurs. The Lean proof also checks the physical distance-two obstruction, the geometric formula for $O$, and the finite bound on its value. [Lean source](Triple63.lean)

There is more rigidity in these two cases. Start with the set $T$ of six-faces having an odd number of globally full roots. Each degree-six vertex contributes one locally full flag at the unique signed six-face omitting its two missing directions. In any order, toggle these flags to produce the set of faces with odd $c$. Let $B$ consist of the six-faces with $L=1$. In the first row $B=\varnothing$. In the second row it contains the six faces fixing pairs of retained coordinates at the unique degree-four vertex. All remaining local degrees at every face lie above two. For each face define the nonnegative integer
$$
 w_F=(316+4L-2S-c-3(c\bmod2)-6\mathbf1_{L=1,\ c\ {\rm even}})/6.
$$
Its integrality follows from the same two congruences. Let $q$ count toggles that *increase* the symmetric difference from $B$, and $w=\sum w_F$. At the end this symmetric difference has size $|T\triangle B|-n_6+2q$. On any set $V$ of faces, $|V|+2|B\setminus V|=|V\triangle B|+|B|$. Substitution gives the following exact charges.

* In the first row the sums of $S,L,c$ are $17580,0,118$. Consequently $q+w=(72-O)/2$, giving $10,7,6,2$ for the four respective distance patterns. In particular a $466$ pattern can have at most two faces failing to attain the integral maximum.
* In the second row the same sums are $17620,6,119$, with $O=52$. Thus $q+w=|T\cap B|-5$. At least five of the six degree-four flags must be in $T$, and at least 111 of the 112 signed six-faces attain equality. When exactly five flags belong to $T$, all 35 degree-six vertices toggle distinct initially differing faces and all 112 local prices are exact.

Normalize the three roots at masks $0,15,51$. These coordinates represent every $444$ configuration by translation and permutation. Of 7,508 labelled placements of an even degree-four vertex and four retained directions compatible with the square constraints directly forced by the three roots, 636 have five flags in $T$, and 99 have six. Hence 735 pass the necessary test. These counts concern placements with the three labelled roots fixed. The stronger defect identity in this paragraph has a paper proof and physical checks. The Lean terminal covers $1$ and the two structural alternatives. [Physical enumeration and controls](verify.py) · [Recorded counts](checked.json)

## Numerical scope and replay

The stage-62 screen allowed 199,361 ordered side-profile pairs. Adding $1$ on both shores with the smallest admissible $O$ leaves **199,297**. All 64 newly excluded pairs have three full vertices. Of the previous 850 pairs with three full vertices, 786 survive this unmarked screen. Conditional on specifying the first side as the three-root side, 102 profiles survive for $444$, and 65 for each of the other three geometries. These labelled geometry counts overlap. All one- and two-full profile totals stay unchanged under this screen. The degree-profile inputs for these counts include the earlier external flag inequalities. The structural theorem above needs only the six-face star inequality.

From this directory run the following commands:
~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B verify.py
python3 -B kernel.py --lean /absolute/path/to/lean
python3 -B audit107.py
~~~
The first command uses Python 3 and NumPy with the previous stage's public price tables and the known 682-edge certificate. It compares physical six-faces, signed-coordinate cells, the independent coordinate-type count, a square-containing negative control and a word for each of the four achievable root geometries. It used 0.523 CPU seconds. The second command built four modules from source with Lean 4.19.0 and its standard library in 93.454 CPU seconds and 94.411 elapsed seconds. All printed axioms were standard Lean axioms. [Kernel receipt](kernel.json)

The third command is an independent check of the last periodic crossing chart in the direction profile $(88,85^7)$. Its complete five-cube computation starts from the 4,096 three-cube masks, validates that 106 horizontal edges are attainable on the exceptional mask, and excludes 107. [Separate proof, boundaries and cost](AUDIT107.md)

## Public evidence as of 3 December 2026

The unrestricted published interval is $682\le\operatorname{ex}(Q_8,C_4)\le683$. Rechecked the paper and the default-branch commit identifiers at approximately 06:37 Beijing time. The authors' arXiv revision remains v2 of November 29 and their repository remains at `47fa353234ddb9adeab83dd91abbae16e649a52b`. The MathRSI, Minamoto and we-star heads remain `8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d`, `b94577fd5e06e62e1c6895b7e4d2b0abeaea411b` and `bdfb39eefa52bc93cf2f25441d4d4124d43065b1`. The recheck found no public solution to the unrestricted 683-edge decision. [Paper](https://arxiv.org/abs/2611.27284v2) · [Authors' repository](https://github.com/zhelizhou/hypercube-c4) · [Minamoto's construction](https://github.com/minamominamoto/c4free-hypercube) · [MathRSI archive at v6](https://github.com/lisresearchgroup/math-rsi/tree/6171bf703c008e99ca4cb6e9f856a44fde6c3214/plugins/hypercube-extremal/archive/q8-683) · [we-star](https://github.com/mizopl/we-star)
