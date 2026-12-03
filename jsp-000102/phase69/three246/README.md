# Three equal 246-edge shores

Among the 109 boards in the intersection of the [geometry and parity filters](../threecuts/geometry247.json), precisely **114, 256 and 384** require 246 horizontal edges on each of their three chosen seven-faces. These numbers are zero-based indices into the [original boards](../threecuts/base.json.gz). A single incompatibility excludes all three. Here horizontal edges are all edges except those in the heavy direction.

## The common configuration

Label the eight five-cube rooms by three bits in the board order, with a 1 on each selected side. The seven-face comprising rooms 0, 1, 2 and 3 has 264 horizontal edges. Hence both its heavy layers must attain the six-cube ceiling of 132.

Room 2 has 11 selected heavy edges and 44 edges in the four residual directions. Room 3 has 14 and 40, respectively. There are 23 edges between them, so together they form a third 132-edge six-cube. The board also requires exactly 23 edges between rooms 1 and 3.

## An oriented degree statistic

In the latter 132-edge cube on rooms 2 and 3, fix a heavy bit. This gives a five-cube $F$ with a marked direction from room 3 to room 2. Record the numbers of edges inside the two four-cubes, in order 3 then 2, the number between them, and the statistic

$$\sum_{xy\in E(F),\, x\in3,\, y\in2} d_F(x)^2 d_F(y).$$

Both degrees are measured in $F$. Across the two heavy layers, the two signatures are $(20,22,11,441)$ and $(20,22,12,463)$, in either order. This follows by a scan of the [122 six-cube representatives](../../phase64/census/atlas132.json.gz), all distinct ordered pairs of directions and both side orientations. The only marked anchors are rows 73 and 91 with heavy axis 5, separating axis 4, and **room 2** at bit 4 equal to 1. The enumeration indexes vertices and directions from zero.

Now extend each of these five-cubes to the 132-edge six-cube in its heavy layer of the seven-face 0123. The added direction is the bit distinguishing rooms 0 and 1 from 2 and 3. In every 132-edge representative, mark the added direction, a different separating direction, either side of the added direction and either side of the separating direction. Among the resulting $122\cdot6\cdot5\cdot2\cdot2=14{,}640$ marked views, the first signature requires **at least 13** edges between rooms 1 and 3. The second requires **at least 12**. Thus these rooms require at least 25 in total.

The statistic is invariant under any isometry of the five-cube preserving the distinguished direction and its chosen side. The two high layers can be relabeled independently for this necessary test. Any actual completion induces such a marked view, including when an isometry reverses either direction. No relative alignment between layer representatives is imposed.

## Independent checks and boundaries

[The receipt](receipt.json) has the signature histograms, input and source hashes and the two actual extension histograms. As a separate check, fix each of the two anchors and take each full five-cube edge set in its actual coordinates. Pick each 132-edge graph, each possible added axis and each of its two sides. Try every permutation and translation on the five remaining axes. Discard a permutation only if the five directional counts disagree, and retain placements only on exact equality of the selected edges of the five-cube. The whole other layer and all joining bits follow under the same map. There are respectively 2 and 14 distinct completions of the two sections of each anchor. Both independent minima agree with the signature bounds.

[The positive control](near.edges) realizes the isolated seven-face of board 384 on rooms 1, 3, 5, 7. All 298 edges and 672 squares are checked. Its direction sizes are $(42,42,40,42,52,40,40)$. The face alone satisfies its required counts. The incompatibility arises when adjoining the 132-edge cubes.

[Moment69.excludes](Moment69.lean) proves the impossibility of the marked completion on the raw [six-axis words](marked.txt). The theorem computes from physical edge bits, without assuming the two anchor signatures or the 13 and 12 prices. It uses native reflection with propext, Lean.ofReduceBool and Quot.sound. The [132-edge census completeness](../../phase64/censuscheck/README.md), the applicability and coverage of the earlier board filters, and the transport of the oriented sections from a hypothetical eight-cube to the marked data are separate inputs. The Python checker reads and verifies the three board IDs and their relevant counts. The moment lemma alone does not exclude arbitrary 246-edge shores.

~~~sh
python3 -B replay.py
lean -j 1 -DwarningAsError=true Moment69.lean
~~~

The Python script needs only the standard library. The Lean file needs Lean 4.19.0 and marked.txt beside it. The independent Python rerun used 1.278 CPU seconds. The final single-threaded Lean compile took 9.28 seconds elapsed. No SAT refutation enters this proof.
