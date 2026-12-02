# A cover of the unrestricted A decision by 68 physical CNFs

Profile A has one direction of size 88 and seven directions of size 85. The [physical dichotomy](../global/Unique59.lean) applies to every such graph, with or without four-cycles. In this SAT encoding the heavy coordinate is zero; permuting it to position seven gives the convention in the Lean theorem. For each pair of light coordinates call its six-face dense when the selected edge count is at least 129.

1. If seven dense six-faces with distinct light-normal pairs contain one geometric heavy-direction edge, translate its seven light bits to zero. For each of the seven normal pairs the dense quadrant is now 00. Choose any seven if there are more. Up to a permutation of the light coordinates, the sets of seven pairs are the 65 unlabeled simple graphs with seven vertices and seven edges. Each hot chart enforces the seven lower bounds and leaves every other quadrant free. The edge at the origin may be absent.
2. Otherwise the kernel theorem supplies a single simultaneous set of coordinate reversals that fixes the dense marks in regular-tournament form. For an arrow i→j, its sole dense quadrant is (1,0). The generator imposes that quadrant’s lower bound and the other three upper bounds of 128. There are 2,640 labeled regular tournaments in three coordinate-permutation orbits. Global reversal can identify some representations; retaining all three is safe.

For both quotients the native census walks the orbit using all six adjacent coordinate transpositions, whose products give all light-axis permutations. It partitions all 116,280 possible hot seven-pair subsets and all 2,640 labeled regular tournaments. This proves coverage. The hot charts can overlap. Each graph satisfying a chart has the original A profile and avoids all four-cycles because every chart contains the [complete physical base constraints](../../phase56/decision-a/README.md). No minimum-defect, repair-size, 7-facet library, vertex degree or heavy-edge selection assumption appears.

The physical base has 1,024 edge variables and a clause for each of 1,792 squares. Each six-face contains 192 actual edges. The inherited binary counting gates encode their exact sum. The count is at least 129 exactly when bit seven and some lower bit are set. The complementary predicate encodes the upper bound. The program checks both predicates on all possible totals 0–192.

| Family | Cases | Variables per CNF | Clauses per CNF | SAT / UNSAT / UNKNOWN |
|---|---:|---:|---:|---:|
| Seven dense faces through one position | 65 | 5,716 | 38,622 | 0 / 0 / 65 |
| Regular tournament | 3 | 34,976 | 269,475 | 0 / 0 / 3 |

The clean Linux survey used python-sat 1.9.dev25 and Glucose4. Each search requested 100 conflicts with an additional 0.30-second timer. Actual counts were 374 to 1,632. Formula construction and this completed survey took 4.394 CPU seconds. An exploratory attempt without a per-formula timer was stopped at 146.609 CPU seconds. A Windows probe produced the same 68 UNKNOWN records in 24.875 CPU seconds, then the native proof logger exited abnormally. The current source separates timed discovery from proof logging. The clean Linux rerun reconfirmed all 68 statuses. Large proof sizes or total solve time cannot be extrapolated from these short probes. The proof archive for these *global* probes is empty. The 215 new local DRAT proofs concern only the stated two- and three-point repair branches.

The explicit 683-edge one-square control maps to seven-face chart 8. It obeys every added face constraint and all exact direction counts, and fails precisely original square clause 432. [Hashes, masks, solver statuses and measured conflicts](probes.json) · [Orbit representatives and sizes](branches.json)

```sh
python3 -B charts.py
python3 -B model.py --check
python3 -B control.py
python3 -B model.py --group seven_faces --index 8 --output /tmp/hot-8.cnf
python3 -B model.py --group regular --index 0 --output /tmp/regular-0.cnf
```

