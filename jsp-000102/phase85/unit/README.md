# One crossing at distance fifteen

Assume a square-free 683-edge graph with D=57 and nearest all-odd distance 15. Choose a nearest repair minimizing its edits across an axis with one even square. Column81.bound gives zero vertical edits. Write A,B for horizontal edit sets on the same labelled seven-cube, the smaller first. Rows82.flat gives seven shared edits, hence B=A+e. A is shortest for its syndrome (square parity pattern), since replacing it by a shorter word and copying the change to B preserves the full syndrome and shortens the pair.

The two shore defect counts add to 56. If A has d defects, e must touch d−25 of them. Each horizontal edge belongs to six shore squares, so d is even and in [26,30]. Generate A when d≤26, B otherwise, by the exact [axis census](../../phase81/axis/README.md) for its size and cancellation count (6m−D_shore)/2, with maximum degree four. The shorter word has degree at most three by a one-vertex switch. A three-vertex path on degree-three vertices with neither link edited has boundary 17 and nine edited boundary edges. Switching it would strictly shorten A. All other possible choices of e are admitted, including disconnected extensions.

The signed-coordinate reduction and the external density tests are described in [three](../three/README.md). Of 33,887 terminal words (33,171 distinct syndrome orbits), no role survives. The field search tested 2,203,791 roles, six in the deeper pass. Geometry and elimination used 7.07 and 20.07 CPU seconds. The receipt records per-block hashes and deep rows. This is a native exclusion.

```sh
python3 -B geo.py /tmp/unit85
python3 -B solve.py /tmp/unit85 --two
python3 -B ../audit85.py /tmp/unit85 unit
```
