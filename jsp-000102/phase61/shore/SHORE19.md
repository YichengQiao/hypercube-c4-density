# The nineteen-edge shore calculation

For distances $(1,d,d+1)$, $2\le d\le6$, the canonical triple in the seven-cube consists of vertices $0,1,2^{d+1}-2$. The indicator $C$ of the cut is the XOR of the three vertex stars. The theorem `Shore19.cutNineteen` counts $|C|=19$ on all 448 physical edges in each of the five cases. With lower and upper repair masks $A,B$, let $H=C\triangle B$. From $|A|=4$, $|B|=8$ and $|A\triangle H|=9$, `Shore19.twoCases` proves that the possible triples $(|H|,|C\cap B|,|A\cap H|)$ are $(11,8,3)$ and $(13,7,4)$. It does not assume any enumeration of the repairs. `Shore19.lowerOutside` gives one lower edge outside $H$ in the first case and zero in the second. Both results follow from the edgewise identity $|P\triangle Q|+2|P\cap Q|=|P|+|Q|$, proved for arbitrary masks in `Shore19.symmetricIntersection`.

The fourth edge is constrained further. Each seven-cube edge has six incident coordinate squares, indexed by their second axis (`Shore19.sixThrough`). A different edge is incident with at most one of these squares (`Shore19.sharedAtMostOne`). The proof uses the four physical lower-endpoint/axis codes of the rooted square. Among three distinct edges the 18 incidences give at least 12 odd squares (`Shore19.prefixTwelve`). If a fourth edge brings this to 16, it must lie in a square containing at least one of the first three (`Shore19.fourthMustShare`). These last two theorems take square-incidence counts as arguments. The identification of globally numbered squares in `far.py` with equivalent edge-rooted transverse-axis coordinates is geometric and is not a verified implementation link. The group normalization, the catalogue, and the subsequent native searches have separate evidence.

Lean 4.19.0 needs only `Std` and the source `phase59/formal/Triad59.lean`. In the commands below, start in `jsp-000102/phase61/shore`; temporary outputs stay outside the checkout.

```sh
build=$(mktemp -d)
export LEAN_PATH="$build"
lean -j1 -DwarningAsError=true -o "$build/Triad59.olean" ../../phase59/formal/Triad59.lean
lean -j1 -DwarningAsError=true -o "$build/Shore19.olean" Shore19.lean
```

The completed shore module took 4.16 wall seconds in the local single-job compilation after its parent was available. Its eight printed axiom lists use only the standard Lean axioms.

