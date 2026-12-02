# Three-cube tangents at the revised seven-cube weights

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

Using the November 29 seven-cube bound and its transfer inequalities, the asymptotic edge density of square-free hypercube graphs satisfies

```
p ≤ 33014211601232523515217910964651138772813511935352
    /55872731301609944710347642867945140976778416545865
  = 0.5908823648340462564341405684293185027454808641649498833…
```

This improves the authors' archived rational upper bound by approximately 0.00000168279421823106 and the preceding ratio transfer by 0.00000107398077680716. The complete seven-cube catalog upper certificate and the general score-validity argument are cited inputs. This folder independently replays the local three-cube calculations and the exact combination with those inputs. [Authors' pinned proof](https://github.com/zhelizhou/hypercube-c4/blob/47fa353234ddb9adeab83dd91abbae16e649a52b/asymptotic/proof.md) · [Archive and replay scope](../../latest/download-receipt.json) · Preceding transfer (archive `phase11/transfer/transfer.json`)

The new gamma has pure-density weight 111/262144. The remaining three weights sum to v=262033/262144. Dividing by v gives the normalized weights (521479882209321/562711582736384, 4706761770967/562711582736384, 68033/1048132). For each square-free three-cube with e retained edges, the integer tangent witness gives the affine lower bound Nτ≥a+b e, with

```
N = 124562358648601363035894611630358528
a = 17986657416733589487640055887360
b = −2507103960139480442470137911280.
```

The minimum is attained at e=7 and e=8. One verification constructs all 2,902 legal labelled masks and their 48 frames. The other sums the Gram terms, edge-root positive-semidefinite corrections and 35 copositive tangents on the 99 symmetry orbits using the archived flag histograms. Their integer scores agree on every orbit. All three factors share the same copositive corrections; their normalized weights sum to one. Each Gram term retains its individual normalized weight. The edge-root corrections have nonnegative limiting expectation before subtraction. Justification of the local charges (archive `gram/cop/README.md`) · [Integer witness](witness.json)

Write S=2^46 and D=1680S. In the notation of the archive, the inherited inequalities give EΓ≤B+t(I/(32S)+s p). The old three-kernel slack in the new gamma gives EΓ/D≥p+v Eτ. This uses the nonnegativity of the remaining gamma terms and the byte-identical factors verified inside the new release. Since E e=12p, solving gives

```
p ≤ [B+tI/(32S)−Dv a/N] / [D−ts+12Dv b/N].
```

The checker verifies positivity of the denominator, the two independent support-line calculations and the reported fraction. The final search took 6.641 CPU seconds on a single thread, and two preliminary searches used another 3.344 CPU seconds. Replaying the final arithmetic took 0.359 CPU seconds and 0.406 elapsed seconds. This asymptotic upper bound leaves the value one half and the eight-dimensional 683-edge question unresolved.

From this directory with the pinned project inputs present, run `python -B check.py`. The optional single-thread NumPy search is `python -B search.py`. The integer checker needs only the standard library. [Exact replay](replay.json) · [Checker](check.py)
