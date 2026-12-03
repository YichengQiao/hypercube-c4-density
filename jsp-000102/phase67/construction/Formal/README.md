# Retaining seed edges along two directions of the eight-cube

For any pair of distinct directions, keep every edge of the specified 682-edge seed in those two directions. A square-free extension can contain at most 682 edges. All other edge choices are arbitrary, including additions in the two specified directions. The seed attains 682.

## Lean statements and assumptions

* `Keep67.weakDual` proves an integer inequality for an arbitrary finite list of edges and list of priced constraints. If all required edges are selected and each constraint holds, the objective times its scale is at most the sum of its priced capacities and one correction per edge. For a required edge the correction is `scale − load`. For a free edge it is `max 0 (scale − load)`. The proof sums the two possible values of each edge and interchanges the two finite sums. Lean reports `propext` and `Quot.sound` as dependencies.
* `Keep67.Q8.atMost682` applies this theorem to the actual 1,024 cube edges. An edge has code `8*x+i`, with bit `i` of the lower endpoint `x` zero. A face with free-coordinate mask `s` and base `z` contains this edge exactly when bit `i` belongs to `s` and clearing the bits of `s` in `x` gives `z`. The hypotheses are membership of the ordered axis pair in the list of all 28 pairs, inclusion of the prescribed seed edges, and the coordinate-face inequalities in `localBounds`. For a square-free graph the required bounds in dimensions two through six are respectively 3, 9, 24, 56 and 132. The first is the definition of square-freeness. The others are known extremal results supplied to this module as hypotheses. The upper bound itself is the integer sum of selected-edge indicators. [Zhou, Table 1](https://arxiv.org/abs/2611.27284)
* `Keep67.Q8.allPrices` checks 19,413 positive weights, the coverage of all 28 direction pairs, the geometry of every priced row, and the exact per-board numerator evaluated using all 1,024 edge loads. At scale 1,000,000 the minimum numerator is 682,000,040 and the maximum is 682,000,109. `Keep67.Q8.witness` checks the edge count of the actual seed and all 1,792 coordinate squares. The two finite computations use Lean's `native_decide`. Lean reports `Lean.ofReduceBool` among the dependencies of the concrete upper bound and witness.

## Replay

From this directory with Python 3 and Lean 4.19.0 installed, run

```sh
python -B replay.py --lean /absolute/path/to/lean
```

The program checks the locked files and compiles the two modules in order into an empty temporary directory. The two small text inputs permit an offline build. To compare them byte for byte against the original stage-67 integer prices and the stage-64 physical edge list, run `python -B export.py` in the full project tree. The seed edge-list SHA-256 is `971ef59ed01404e435c44c0b47cf110f7ba0742dbcac94f9538b1c20615fa0b9`. Each packed price token stores `price*65536 + 256*s + z`; the first three columns identify the two directions and the claimed numerator.

On Windows the successful general proof used 0.734375 process CPU seconds and the physical 28-board build used 16.140625. The successful builds used the same two-source order as the replay command. Including failed edit iterations, the measured Lean processes used 19.171875 CPU seconds. The original mathematical seed, price search and upstream small-cube results have separate provenance and costs.
