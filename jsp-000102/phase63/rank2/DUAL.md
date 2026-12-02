# Signed-certificate reduction of the two-period A branch

The starting set consists of every 40-hole mask of Q7 whose full translation period group has dimension two and whose three nonzero periods all have Hamming weight at least three. For an A graph the latter condition follows from the physical one-slot and two-coordinate bounds. There are 78,861,619,200 labelled masks and 542,123 isometry classes. The earlier parallel-cell and local integer screens leave 25,027 classes; the five-cell scalar frontier before its last integer test has 26,093. [Full orbit argument, stabilizers and earlier gates](RANK2.md)

There are **3,731** classes after checking signed combinations against all 26,093 scalar survivors. They represent 547,205,120 labelled masks. Each row of the present open table records the space representative index, the 32-bit ten-coset mask and its multiplicity with that space fixed. Multiply the last entry by the number of conjugate spaces for labelled counts. There is no remaining three-period chart; masks with at most one period lie outside this enumeration. [Open table](dual-open.json.gz) · [Integer verifier and counts](dual-check.json)

| Weights of the three periods | Initial isometry classes | Remaining | Remaining labelled |
|---|---:|---:|---:|
| 3,3,4 | 137,994 | 224 | 33,143,040 |
| 3,3,6 | 31,296 | 81 | 12,539,520 |
| 3,4,5 | 178,422 | 1,811 | 279,525,120 |
| 3,4,7 | 17,269 | 177 | 22,216,320 |
| 3,5,6 | 47,278 | 419 | 59,566,080 |
| 4,4,4 | 50,432 | 199 | 25,139,520 |
| 4,4,6 | 31,296 | 41 | 5,203,520 |
| 4,5,5 | 48,136 | 779 | 109,872,000 |

For each specified period group the 448 physical light slots form 112 orbits of size four. Sum the actual two-layer occupancy in each orbit. Its range is zero to four, or zero to eight if the endpoints touch a crossing hole. Each light direction sums to 85. For any light cell sum its upper bound over the four translations; a slot orbit's coefficient is its number of occurrences in the cell. No horizontal graph is required to have any of these symmetries. The inequalities are the exact local capacities in dimensions two through four, the separate-layer and upright-cube bounds in dimensions five and six, and the upper bound 106 on all 91,440 ten-hole shapes identified by the local census. This is the argument of `Transfer63.orbitPrice` with a four-element group.

The optimization code supplies nonnegative **integer** row multipliers. The independent verifier re-enumerates all physical slots and cell representatives from the seven-bit space, reconstructs the box endpoints and integer right-hand sides used in each certificate, and checks that their weighted total is strictly below the box minimum. It does not invoke a solver or read a matrix produced by the optimizer. It accepts 22,362 certificates. Intersecting the remaining set with the prior integer gate gives the open table above. The numerical matrix replays in this directory are native Python. The eight earlier rank-three signed certificates have a separate Lean replay.

The five-cube input has 179 classes with ten missing crossings and a period, corresponding to 135,408 labelled masks. In 119 of these classes (91,440 labels) the horizontal maximum is at most 106. The other 60 have physical witnesses of at least 107. For the primary exact negative tests a layer with at least 54 edges is used as an anchor; every relative placement of the holes is tried. A separate code path checks the classifications and witnesses with physical formulas and independent enumeration. [Primary records](price10-12-179.json) · [First twelve records](price10-0-12.json) · [Independent full audit](localcheck.json)

From this directory run `python3 -B dual_check.py` to verify all eight compressed certificate shards and regenerate the open table. It requires only the standard library and approximately three CPU seconds on the test machine. The 26,093 LP discovery runs used approximately 161.45 CPU seconds. Exact discovery for the 179 small local masks used 83.38 CPU seconds and the independent full local check used another 70.75. Direction and period enumeration commands are in [the subset and orbit report](RANK2.md). The seed-fixed sample in `lp-pilot.json` was used only to estimate discovery cost.
