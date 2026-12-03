# Fixed 302-edge facets and the affine span of fourteen far holes

**Result.** Suppose a square-free graph has 683 edges with direction sizes `(88,85,85,85,85,85,85,85)` and contains one of the twenty oriented regular 302-edge facets in the phase 64 catalogue. Its opposite seven-facet has 296 edges. In its distinguished direction there are 50 selected edges and 14 missing edges, indexed by the six-bit addresses of their lower endpoints. For all twenty roots, these fourteen addresses span an affine subspace of dimension at least five over the binary field. If its dimension is five, its unique containing hyperplane has normal 59, 61 or 62 in the published labels. **For roots 12 through 19 the fourteen addresses affinely span the entire six-dimensional space.** Translation periods are unrestricted throughout. This result concerns the far mask itself and does not assume that either mask shares a period with the other. [Physical seven-facet catalogue](../../phase64/census/facet302.json) · [Projection counts](halves.json) · [Eight-root terminal certificate index](independent.json)

## Physical model

The six far light direction counts are 43,43,43,39,39,39. The far heavy count is 50 and the eighth-direction count is 85. The 576 physical decisions are the 64 far heavy slots, the 384 far light edges and the 128 joining edges. For slots 1 through 64 the variable is true precisely when the heavy edge is absent. The base formulas substitute the known 302-edge facet, enumerate every one of the 1,792 squares, forbid selecting all four sides, and impose the exact direction counts. Auxiliary variables encode totalizers. In eight disjoint cells the default formulas also enforce the corresponding verified local upper bounds as a function of the eight physical hole indicators. For a local bound n, a mask maximal among masks with that bound gives a clause requiring either a hole outside that mask or at most n selected local edges. Monotonicity under adding holes validates the implication. An optional switch applies these upper bounds to all twenty partitions. They are logical consequences of the graph constraints.

The twenty default formulas have 9,398–9,406 variables and 60,560–60,974 clauses. All twenty target probes were UNKNOWN. We requested 650 conflicts on roots 0 and 17, and 220 on the others. Glucose 4 used 7,048 conflicts in total. We reconstructed a real 296-edge far layer and chose all 64 even joining positions for each root. The resulting twenty 662-edge graphs satisfy the same physical formulas at their own joining count. Independent edge-list checks verify all 1,792 squares. Swapping one join to the other end of a common layer edge preserves the count but creates a square; the formulas rejected all twenty altered inputs. Generation and all checks used 2.2205 CPU seconds. A SAT target is exported as an edge list and checked separately. [Model](extension.py) · [Formula hashes, budgets, results and controls](physical.json)

## The 63 possible normals

For each nonempty subset of at most four of the six light axes, partition the far addresses into coordinate cells. In each cell the phase 63 table gives the maximum number of horizontal edges in the two heavy slices for its exact missing-slot mask. For six-bit normal a, assign each vertex x to side a·x. For a cell and a pair (i,j) of hole counts on the two sides, enumerate its masks and retain the greatest tabulated capacity. Max-plus convolution over the disjoint cells then gives the exact best sum of local capacities for each whole-half count (i,14−i). A count is impossible if this sum is below the total for the partition’s directions. Applying the 56 partitions gives the following ranges for the count on side one. Applying all twenty additional known-facet conditional partitions gave the same ranges. The transfer bounds are shared inputs certified in phases 63 and 64. [Cap source](../../phase63/transfer/caps.txt) · [DP](halves.cpp) · [Per-normal receipt](halves.json)

| Allowed count | Number of normals |
|---|---:|
| 4–10 | 6 |
| 3–11 | 25 |
| 2–12 | 8 |
| 1–13 | 21 |
| 0–14 | 3 |

Only the last three normals permit a constant on all fourteen holes. Their nonzero pairwise sums are 3, 5 and 6, each already excluded. This follows the ordinary criterion for the affine span: normals constant on a nonempty set form a vector subspace. Thus a mask can occur in at most one of the six exceptional cosets. Bit permutations of the first three axes and translations preserve the unconditioned far profile. These maps identify the six far-only tests; when a 302 root has been fixed, its conditional tables are transported separately for each of the six cases.

## Exhausting the exceptional cosets

Within the standard coset with normal 62, split its 32 positions into two sixteen-element sets by bit zero. Enumerate both 16-bit half-masks with total cardinality fourteen. Thirty of the 56 capacity tests split into separate summands on the two halves. Intersect precomputed threshold bitsets for the second half given the first, then evaluate all remaining 26 coupled tests on actual 64-bit addresses. This covers all 471,435,600 masks in the representative coset. Of these, 36,268,672 pass the separable tests and 11,283,552 pass all 56. Across the six disjoint cosets the corresponding counts are 2,828,613,600 and 67,701,312 before and after all 56 tests. Conditional capacity tests using each actual root retain a total of 7,565,574 root/mask pairs across the twenty roots. For roots 12–19 they retain the 162,324 distinct labelled boards shown below. The exhaustive run took 11.4254 CPU seconds, including compilation and comparison of physical masks in those eight roots. [Physical scan](hyperplane.cpp) · [All 120 branch totals, slack and hashes](hyperplane.json)

Every pair is grouped only by an actual isometry of its fixed 302-edge graph. For a partition, its slack is the sum of the eight conditional capacities less its prescribed total. At zero slack all eight cells must be optimal. We rebuild the complete tables of attaining physical words by the independent twenty-bit enumeration from phase 64. We intersect physical cell supports, exact direction totals, and the coordinate-square conditions. In any partition with slack up to three a cell with no compatible optimal word has lost at least one. It also loses at least its full capacity less its number of still available slots. If these lower bounds exhaust the slack, every other cell must still be optimal. Finally, in a partition of slack one exactly one cell loses one, so the eight choices of that cell exhaust all completions. Applying the preceding deductions in each branch closes all eight roots. The last split search used 716 nodes altogether, including the roots of its branches. [Physical support propagation](reduce.py) · [Deficit bounds](slack.py) · [Exhaustive one-deficit split](branch.py)

| Root | Labelled masks | Root orbits | After saturated propagation | After slack propagation | Open after branching |
|---:|---:|---:|---:|---:|---:|
| 12 | 19,314 | 3,219 | 197 | 15 | 0 |
| 13 | 19,314 | 3,219 | 197 | 15 | 0 |
| 14 | 17,244 | 2,874 | 165 | 14 | 0 |
| 15 | 17,250 | 2,875 | 162 | 14 | 0 |
| 16 | 22,020 | 3,670 | 319 | 2 | 0 |
| 17 | 21,858 | 3,643 | 320 | 2 | 0 |
| 18 | 22,860 | 3,810 | 332 | 7 | 0 |
| 19 | 22,464 | 3,744 | 333 | 7 | 0 |
| **Total** | **162,324** | **27,054** | **2,025** | **76** | **0** |

A second endpoint proof starts from the same 76 remaining physical masks. For each candidate it uses the earlier forced bits from its saturated pass and rebuilds its full physical CNF. In a partition with slack at most two every nonoptimal cell consumes at least one unit. Forcing an auxiliary flag for such a cell, and enforcing compatible optimal-word consequences when the flag is false, gives a necessary cardinality condition. The 76 strengthened formulas are UNSAT. All archived DRAT files were checked by the independent C checker. The archive contains 7,703 compressed proof bytes plus directory structure. On the two root-17 endpoints we separately regenerated LRAT and compiled `Affine65.Root17Board261.full_unsat` and `Affine65.Root17Board282.full_unsat` with Lean 4.19.0. The certificates took two and three Glucose conflicts. These theorems use `Lean.ofReduceBool` and apply to the full signed formulas. The geometric reductions and upstream caps are checked separately. [Native proof replay](independent.py) · [Signed-formula Lean checks](proof17.json)

The run adding seven roots and the final split for root 17 used 45.544 CPU seconds. Root 17’s preceding saturation/deficit runs used 3.125 and 2.061 CPU seconds. Independent endpoint discovery and C checking used 22.2333 CPU seconds; the separate two-case C/LRAT/Lean replay used 5.6114 CPU seconds and peaked at 598,148 KiB. A separate cold replay reconstructed all 76 formulas and rechecked their signed hashes and archived DRAT proofs in 16.2502 CPU seconds. On roots 0–11, 7,403,250 exceptional root/mask pairs remain after the scalar tests. Full affine-span far masks remain open on all twenty roots. No 683-edge physical graph was found.

## Replay

Use Linux/WSL, GCC/G++ with C++20, Python 3.11+, the project’s pinned `python-sat` and Lean 4.19.0. Start in `jsp-000102/phase65/extension`. The full command reconstructs each retained branch and checks the archived proof bytes. The quick option checks all twenty formulas, numerical half projections and the two Lean cases using the stored frontier.

~~~sh
python3 -B replay.py --lean /absolute/path/to/lean
python3 -B replay.py --quick --lean /absolute/path/to/lean
python3 -B extension.py --root 17 --cnf /tmp/root17.cnf
~~~

All ordinary inputs come from the public phase 63 and 64 transfer, census and reconstruction directories; the proof tools use the existing phase 61/63 certificate parser and C checker. The decision generator and positive controls also use the physical layers in phase 64. The replay writes its generated formulas and binaries to temporary directories. No remote service is needed.
