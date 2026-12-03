# Arbitrary 14-hole masks opposite a fixed 302-edge layer

**All 20 projection formulas are satisfiable at 85 connectors.** Each has a physical 296-edge square-free opposite layer with its required direction counts (43,43,43,39,39,39,50) and a 14-hole mask with trivial translation stabilizer. This demonstrates that imposing the 20 conditional-price tests simultaneously, with no periodicity assumption, permits all 20 fixed-layer types. The chosen physical pairs themselves admit 64–69 connectors. The projected tests bound the best local connector choices separately.

For the fixed 302-edge layer F, the heavy directional count is 38; the opposite layer contains 50 heavy edges. The 64 possible heavy slots of the latter layer are indexed by the low six bits of a vertex. A hole identifies one of its 14 missing heavy edges. The full heavy-direction mask of each documented pair has 26 holes on one side and 14 on the other. A translation exchanging the two sides cannot preserve this mask; any translation fixing the sides also preserves the 14 holes, whose stabilizer was checked directly against all 63 nonzero translations. Thus the combined physical heavy-direction mask also has trivial translation stabilizer.

## Necessary projection and local upper bound

Choose three of the six light directions. The corresponding three-dimensional faces of the 64 heavy slots partition them into eight groups of eight. On each group use the stage-64 conditional price of the corresponding physical Q4 section of F. This price maximizes the number of edges retained in the three light directions of the opposite section plus its selected connectors, with its heavy holes specified exactly. Every physical solution with c connectors must therefore pass the sum threshold c plus its three known horizontal direction counts. This yields 20 necessary simultaneous inequalities. The shared 64 physical hole bits are unconstrained except for their exact weight and these inequalities.

For a single partition we also computed the largest sum of the eight prices subject to exactly 14 holes. For each cell and each possible hole count k, take the largest entry of its 256-entry table over masks of weight k. Convolve the eight lists by max-plus addition and read entry 14. Subtract the sum of the three direction counts, and take the minimum over partitions. This gives **at most 89 physical connectors** for roots 1–8 and 10–19. The resulting bound for roots 0 and 9 is 93; the earlier independent price in `../extend302/dual.json` gives 91 in those two cases. These upper bounds apply to every admissible 296-edge opposite layer of the given direction profile.

## Real graph checks and SAT encoding

`real.py` tests all 663 labelled 296-edge layers from `../extend302`, 36 permutations preserving the direction roles and all 64 effective translations on heavy holes. This makes 1,527,552 placements per root. A reflection in the heavy axis fixes the hole mask. The greatest attained minimum slack over the 20 inequalities, for each root in its archived order, is

```text
2 3 2 2 2 2 2 2 2 3 2 2 2 1 1 1 1 0 1 0
```

For each witness the independent labelled reconstruction checks the 296 physical edges, their seven directional counts, square-freeness, the 14-hole word, its full stabilizer, all 20 individual slacks, the actual optimal bipartite matching and all 1,792 squares after a legal gluing. `real.json` records the physical layer identifier, transformation and results. For example root 0 has mask `0x8109244201688004` and minimum slack two.

In `model.py`, Boolean variables 1–64 encode the holes in vertex order. Each cell entry is monotone nondecreasing when holes are added; the generator checks this for all 256 inputs and all eight bit flips. For threshold j of the loss from the maximum table entry, its truth set is therefore a down-set. For every maximal true mask t add the clause saying that a hole outside t is present or the threshold variable is true. For every minimal false mask t add the clause saying that a hole in t is absent or the threshold variable is false. These clauses characterize each threshold exactly at all 256 masks. The sum of all such Boolean loss indicators is the total cell-price loss. Exact Boolean counting enforces its budget for each partition. The same recurrence enforces exactly 14 of the initial 64 variables. Giving all 64 bits therefore fixes every auxiliary value. Every clause was evaluated on the 20 explicit physical positive assignments. Controls of weights 13 and 15 and the bad weight-14 mask with holes 0 through 13 are rejected on all roots.

The uncued Glucose 4 trials were SAT on roots 0 and 5. The formulas have respectively 21,274 variables and 99,089 clauses, and 20,874 variables and 97,551 clauses. The separate SAT witnesses and all per-formula SHA-256 digests are in `cnf.json`. A SAT witness for these necessary prices does not establish an actual gluing at the requested connector count.

## Reproduction

From this directory run `python3 -B model.py` to regenerate and hash all 20 formulas and check their witnesses. It uses only the Python standard library and the stage-64 `census` inputs. Run `python3 -B real.py` on Linux/WSL with G++20 to regenerate the labelled physical search. For a DIMACS file use `python3 -B model.py --root 5 --cross 85 --cnf root5.cnf`. With python-sat installed, `python3 -B model.py --root 0 --solve --seconds 2.5` repeats the unpinned pilot. Raising `--cross` tests the same necessary constraints at a different connector threshold.

The compressed price input SHA-256 is `5ab28d12761c41d6a77de4464fc4aad91cce742020aa2e7a7856ddcf7d9a9089` and the fixed-layer catalogue SHA-256 is `812d9cf79ffadd33cfa69ec8c6d7a9cee5b67154f10bce099399ae699fac2605`. `census/conditions.py` and `conditioned.cpp` provide the upstream table computation; this module consumes the archived table. Physical enumeration took 1.809 CPU seconds and 2.526 wall seconds, peaking at 195,224 KiB including compilation. The 20 CNF and clause checks including the two pilot solves took 3.406 CPU seconds and 3.460 wall seconds, peaking at 90,464 KiB. The recorded Glucose solve times were 0.086 and 0.041 CPU seconds.
Both verification commands are included in `python3 -B ../layers/portable.py --full`, which uses public inputs in a new empty directory. The saved SAT witnesses can be checked offline without a SAT solver.
