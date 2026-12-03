# Five crossings and a split of 5+10 edits

Let a hypothetical square-free graph with 683 edges and 55 even squares have minimum repair distance 15 and a minimizing axis with five even squares. A repair is a set of edges to flip to make every square odd. We exclude the case with no edit along this axis and five edits on one shore. The exclusion applies regardless of the edge counts by direction.

In common seven-cube coordinates the two edit sets have symmetric difference of size five. They have five common edges, so the small word is a subset of the larger. The copying bound gives minimum repair length at least five on either layer, hence the small word is shortest and has maximum degree three by switching a vertex star. Both minima are at most ten. By the earlier [low-defect census](../../phase81/five/README.md) both shores have at least 18 defects. The counts are even and sum to 50. The five-edge shore has at most 30 defects. Orient the ten-edge shore above and use the [seed generator](../../phase81/axis/README.md), with degree at most four and exact horizontal cancellation, to fix this shore by a common isometry of both. Check all five-subsets with the required degree and defect count. Minimum loss peeling, the single- and double-star cuts and symmetry normalization have the same justification as for the earlier generator.

The code rejects exact shorter cuts on up to four vertices, and tests that the minimum crossing count is five. On every low-count axis both observed shore lengths w must obey 2w+v≥15 by copying. Signed coordinate permutations identify patterns only after comparison of the full transformed set of 55 squares. Equal patterns suffice since any 15-edge representative gives an odd source at minimum distance. This computation does not require a positive-loss hypothesis.

The universal [deletion role and source-field tests](../../phase80/connected/README.md) run with 55 in the defect assertion. This is a native search with earlier density and distance inputs. It retries every undecided role at depth 40 and requires none to remain. [The independent checker](../audit83.py) reconstructs actual square masks, verifies the split and both counts, and checks complete coverage of the output rows by the final quotient, using the independent exact isometry code of phase 82. It does not verify completeness of the initial growth or the field propagator.

Of 1,015,415 entries, 1,009,079 reach the density tests, including 1,005,969 distinct isometry classes of defect sets. All 99,048,646 roles close, 333 after deeper checking. Recorded CPU seconds are 17.08 for geometry, 1,488.52 for density and 44.57 for the audit. The largest reported peak RSS was 577,428 KiB.

~~~sh
python3 -B geo.py /tmp/nested83
python3 -B solve.py /tmp/nested83 --two
python3 -B ../audit83.py /tmp/nested83 nested
~~~
