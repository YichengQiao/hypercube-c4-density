# Keeping the 84 old connectors and adding any one of the other 44

Choose either original 299-edge facet. Prescribe every connector bit to be the old 84-position set together with a single new position. The other facet may be any subgraph of Q7. In all 88 such problems a square-free gluing has at most **682** edges. For the two problems with added position 39, the original 85-connector graph gives equality after deleting the appropriate free horizontal edge, as proved separately by `Shore57.exact`.

The public 683-edge single-square graph identifies all input positions. Its old 84 connectors result from deleting (39,167). An edge in the fixed facet joining two of the 85 prescribed positions forbids the corresponding free-facet edge. Among the remaining free edges each stored, edge-disjoint coordinate square forces a separate omission. For example a board with 356 eligible edges and 60 disjoint squares has at most 296 free edges. The certified free-facet upper bounds 294, 295, 296, 297 and 298 occur in 2, 7, 21, 26 and 32 cases, respectively. Add 384 for the fixed facet and connectors. An upper bound in this distribution need not be attained on its board.

## Independent physical replay

From this directory run:

~~~sh
python3 -B verify.py
python3 -B generate.py
~~~

The first command uses only Python's standard library, `charts.json`, `verified.json` and `../layers/one-square.edges`. It reconstructs all 448 Q7 edges, 672 squares and both horizontal facets. It checks each selected square against the actual forbidden edges and counts the union of its four-edge boundaries. The 88 distinct keys are compared with the independently computed Cartesian product of the two sides and the admissible positions. The second command compares every generated Lean module with the physical tables. The packed square file hashes to `2019237ad005f9187696f1383038af57afdaebca0a75394755ff035fcfb71fcb`. Numerical packing optimization is unnecessary for either replay.

## Formal scope and runtime

~~~sh
python -B replay.py --lean /absolute/path/to/lean
~~~

The default fresh-directory build uses Lean 4.19.0 and earlier stage-56 and stage-57 sources. `ShoreBatch57.Fast.all_upper` applies to every assignment on actual cube edges agreeing on the fixed facet and all connectors, under the sole further assumption that every physical square has fewer than four edges. `ShoreBatch57.upper` proves how any certified partition gives the bound. `ShoreBatch57.coverage` verifies the positional coverage. The fast final evaluation of the 88 explicit partitions uses `Lean.ofReduceBool`; the other reported axioms are `propext` and `Quot.sound`. The default cold receipt records 55.172 CPU seconds, 55.496 wall seconds and a peak of 2,534,473,728 bytes for a single process. Over 43 wall seconds were spent rebuilding the inherited `Wedge` module.

The optional `--full-kernel` mode requests ordinary kernel reduction of every board's geometric partition. A pilot completed the first group of eight. The 88-board result reported here relies on the full fast build and the independent physical table replay. No all-88 ordinary-reduction run is claimed.
