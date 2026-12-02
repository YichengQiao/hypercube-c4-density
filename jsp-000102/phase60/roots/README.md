# Rooting a dense six-face in the three regular tournament cases

The [three global tournament formulas](../../phase59/global-cases/README.md) use representatives in the order given by their numeric masks. A tournament automorphism permutes these seven light coordinates. It need not preserve the selected subgraph of the cube. If a candidate has a distinguished dense face, for example one attaining the largest edge count, the face can be moved to one representative in the orbit table, while the entire candidate graph is moved with it.

| Chart | Tournament mask | Automorphisms | Light-coordinate orbits | Dense-face orbits |
|---|---:|---:|---:|---:|
| 0 | 17976 | 7 | 1 | 3 |
| 1 | 22066 | 3 | 3 | 7 |
| 2 | 85298 | 21 | 1 | 1 |

Thus chart 2 permits fixing the first light-normal pair as the position of a densest light-light six-face. In charts 0 and 1 the program gives respectively three and seven representatives for the same branching operation. Ties can cause overlap. All bits of the physical graph remain free subject to the chart and root condition. The calculation enumerates all 5,040 permutations independently for each tournament, verifies orbit-stabilizer, and partitions the full sets of seven normals and 21 faces. The complete physical exclusion of even one of these three charts remains open. [Representatives and orbit members](roots.json)

Run `python3 -B replay.py` in this directory. Generation and validation took about 0.06 CPU seconds.
