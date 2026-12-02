# A-profile CNF with eight non-unate crossing fields

The bundled DIMACS formula has **3,336 variables and 22,384 clauses**. Projecting its solutions onto variables 1–1,024 gives exactly the square-free eight-cube graphs with direction counts 88, 85, 85, 85, 85, 85, 85, 85 in this order. Hence it covers profile A up to cube isometry. The recorded four-second single-worker search returned **UNKNOWN** after 302,974 conflicts and 12,691,704 propagations (3.9844 CPU seconds, 4.0432 elapsed). This is a supplemental encoding, with no decision on existence.

## Why every A solution survives

For a crossing direction i and each of its 128 parallel edges, retain the seven coordinates perpendicular to i as the vertex address. Let F be the Boolean field of selected crossing edges and let M = 1 − F. A Boolean field is unate if independently reversing some of these seven coordinates makes its true set a downset. This property is the same for F and M, since complementing a downset makes an upset and reversing all seven coordinate signs makes that upset a downset.

A field is unate exactly when each of its seven coordinates has at most one type of strict transition between a lower and an upper neighbour. To see sufficiency, orient each coordinate so that every individual step from 0 to 1 preserves or decreases the function. Concatenating steps proves the downset condition. Necessity follows by examining single steps. Consequently F is non-unate exactly when **one and the same** transverse coordinate has both a 0→1 step and a 1→0 step, possibly at different addresses.

`Monotone61.no_downset` rules out a downset of missing crossing edges for the chosen vertical axis of a 683-edge, square-free cube with every direction count at least 85. Its explicit premises include bounds of 56 and 132 edges on the indicated five- and six-dimensional faces. The standard extremal bounds for Q5 and Q6 therefore enter the correctness of this supplement. These bounds are inherited mathematical inputs and are not encoded in the suffix. Permuting coordinates can send any proposed crossing direction to the vertical axis. All seven coordinate reversals preserve square-freeness, the size and the face-bound hypotheses. Thus the theorem rules out every unate field for each of the eight crossing directions. When crossing an 85 direction, the seven eligible transverse coordinates include the 88 direction. [Formal theorem](../monotone/Monotone61.lean) · [Earlier unrestricted A formula](../../phase56/decision-a/README.md)

## Existential encoding

For fixed i allocate seven one-hot selectors and four seven-bit addresses x, x', y, y'. Pairwise conflicts and one disjunction choose exactly one transverse direction j. In bit j both pairs have bits (0,1). In every other bit they agree within each pair. A truth-table lookup into the original physical edge variables forces F(x), F(x'), F(y), F(y') to equal (0,1,1,0). For example, at each possible address t the clause says “address differs from t, or the edge has the required value.” Each witness supplies an auxiliary assignment, and every satisfying auxiliary assignment supplies those two physical steps. Different crossing directions use fresh variables.

Each direction adds 35 variables and 590 clauses (22 selector clauses, 56 address relations, 512 lookups). The eight-direction supplement adds 280 variables and 4,720 clauses. The parent has 3,056 variables, 17,664 clauses and already fixes the exact labelled A profile. The complete uncompressed DIMACS has 592,497 bytes and SHA-256 `b7db66c75d2ddfea26c6b0ae0c46ffe737e767d74ef21d0ae026477a66c87562`. Its bundled gzip is 86,029 bytes, SHA-256 `29e72cbb2c7fe66f3e01d2f65cbd692c98c64863f3974ed1551851a69c98ffb0`. The generator checks the parent hash, retains its clauses verbatim, and checks the new clauses for duplicates and tautologies.

## Checks

Run from this directory. Generation needs only Python 3 and the hash-locked phase-56 A formula. SAT checks use the Python-SAT Glucose4 binding; the checker also recognizes the existing Windows installation in the project's proof directory. The bundled compressed DIMACS can be decompressed directly.

```sh
python -B encode.py
python -B check.py
python -B probe.py --seconds 4
```

The independent truth-table oracle searches all sign reversals for a downset orientation. On every crossing direction of Q2, Q3 and Q4 it agrees with SAT projection on every Boolean table. The numbers of accepted tables per crossing direction are 0/4, 2/16 and 152/256. All 4,096 labelled physical edge sets of Q3 were also tested against the simultaneous three-axis formula, with exactly eight accepted.

The eight-dimensional controls use two actual local edge lists and a constructed labelled A field. A 674-edge square-free graph and a graph with exact A counts and 22 squares both pass the supplement, while the respective direction-count and square constraints reject them in the full formula. Initial binary segments of sizes 88 and 85 in the eight columns fail the supplement as expected for monotone fields. The recorded checks took 0.297 CPU seconds. [Truth-table and physical results](check.json) · [Timeout record](probe.json)
