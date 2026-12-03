# Synchronizing three physical shore repairs

The three modules use the eight-cube `Core75.Graph` representation and the physical counts, parity and cut predicates of `Shared78`. A shore repair for axis $i$ is odd on each square avoiding $i$. The results do not assume square-freeness or a lower bound on the number of edges.

* `Pivot79.synchronize` takes three distinct axes, their three repairs and three vertex subsets of size at most ten whose boundaries give the respective discrepancies on the six directions shared by each pair. Their symmetric difference is empty. Its indicator is invariant under the five remaining coordinate flips. By `Pivot79.orbitMass` its mass is a multiple of 32, whereas its mass is at most 30.
* `Pivot79.gauge` assigns the intersections of incident pivot sets as the three colors. They are disjoint and each pair gives back its pivot as a symmetric difference. If each input is odd on its specified shores, there is a full odd labelling $H$. In every direction outside its cut, each input agrees with $H$ after switching by its color's vertex boundary. `Pivot79.onSwitch` and `Pivot79.oddSwitch` give the physical switching formula and preservation of oddness.
* `One79.cheaper` assumes a total of at most 63 edits among three repairs and at most 31 disagreements in the six shared directions of the first two. A full odd labelling exists within the sum of the first two edit counts. Use [Cut79](../Cut79.lean) to choose a pivot whose size is at most one third the shared disagreement. Discard the larger shared edit set, saving at least half the disagreement, and stitch the repairs. The remaining pair of directions has uniform parity. If it were even then the third repair, which is odd there, would differ on 64 disjoint squares. The triangle inequality forbids this.
* In `Zero79.stronger` the first repair makes no edits, and the sum of the other two costs is at most 63. The resulting full odd labelling is within the **smaller** of the latter costs. The shorter repair costs at most 31, so the same stitching argument applies. For minimum horizontal distances $d_j,d_k$ and minimum full distance $\tau$, this implies $d_j=d_k=\tau$, since restricting a full repair to a cut never increases its cost. `Zero79.short` gives the application when the sum is at most 32.

The threshold 63 for the zero-cost result cannot be raised even under square-freeness. Select edges in directions 1 through 7 according to the xor of the preceding bits (numbered from 0). Select direction 0 by bit 1. This differs from the all-odd prefix labelling on 64 direction-0 edges. Only the 64 disjoint squares on 0 and 1 are even, each with two edges. The horizontal distances for axes 0, 1 and 2 are 0, 0 and 64, and the full distance is 64. The 512-edge example was independently checked by `python -B sharp.py`. Its verification is outside Lean.

## Replay

With Lean 4.19.0 and a directory containing compiled dependencies of `Stitch78`, `Parity78`, `Cut79` and `Join78`, set `BUILD` to that directory and run

    export LEAN_PATH="$BUILD"
    lean -j 1 -o "$BUILD/Pivot79.olean" Pivot79.lean
    lean -j 1 -o "$BUILD/Zero79.olean" Zero79.lean
    lean -j 1 -o "$BUILD/One79.olean" One79.lean
    python -B sharp.py

The Windows build with precompiled imports took 2.35, 1.43 and 1.24 seconds elapsed respectively. The three main statements report only propext, Classical.choice and Quot.sound. The switch parity lemma reports only propext and Quot.sound. The modules contain no custom axioms, unproved placeholders or native decision calls.
