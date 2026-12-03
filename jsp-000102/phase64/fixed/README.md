# Eight fixed heavy masks for profile A

All eight remaining masks of period-weight type (4,4,6) with a saturated partition on four light axes exclude a square-free 683-edge graph with direction profile (88,85,85,85,85,85,85,85). The mask fixes only the 88 heavy edges. The 896 horizontal edges in the two seven-cubes may be chosen independently subject to the square and cardinality constraints.

The input is the 3,258-row stage-63 v2 frontier. The 30 rows of type (4,4,6) were screened for equality on each of the 35 four-axis partitions. Exactly eight rows have equality, each for exactly one partition. They account for 1,128,960 labelled heavy masks with the heavy axis held fixed, using the 70 period spaces of this type and the previously counted exact-period orbits. Removing these eight leaves 22 rows of this type and 3,250 in the full v2 frontier, with 475,274,240 labelled masks. These counts describe this particular subtraction. Other exclusions can be combined by matching masks before updating counts. General profile A and the eight-dimensional existence problem remain open. [Input extraction](input64.py) · [Exact overlap ledger](coverage.json) · [Remaining rows](remaining.json.gz)

| Old index among 41 | Index among 3,731 | Quotient mask | Axes (zero-based) | Physical SAT conflicts at refutation | Integer price gap |
|---:|---:|---:|:---|---:|---:|
|6|2917|0x10a3549|0,1,4,5|106,935|876|
|12|2923|0x10cb189|0,1,3,4|38,539|72|
|14|2925|0x1188d13|1,3,4,5|8,456|4|
|19|2930|0x11a28e1|0,1,2,3|45,672|—|
|20|2931|0x11c4853|1,3,4,5|127,694|324|
|24|2935|0x11d6085|1,2,4,5|18,267|376|
|35|2946|0x3149489|0,2,4,6|UNKNOWN at 182,101|6,660|
|36|2947|0x41143d1|2,3,4,5|54,931|—|

The seven completed SAT refutations and the six completed integer certificates cover all eight rows. The price scale depends on the certificate. For cases 19 and 36 the numerical relaxation found zero uniform violation, and the table uses their complete SAT proofs. The frozen type-A model from stage 56 and the basic full physical fixed-mask counts are inherited unchanged. [C and Lean receipt with all seven full-formula hashes](cold.json) · [Six integer certificates](lp.json)

## Why the four-cell tables cover every graph

Fix four light axes and project the heavy holes into each of the eight resulting four-cubes. A cell has two horizontal layers and a mask of holes. A slot is active when both endpoints have their heavy edges, so an active slot permits at most one horizontal copy. Other slots permit both. The exact local upper bounds from stage 63 sum to 340 for the selected eight cells, equal to the four required directional counts. Every cell must therefore reach its local upper bound. For each optimum we retain the 32 slot multiplicities, represented by the bit masks of slots occupied at least once and twice. [Prior local capacities and proofs](../../phase63/localproof/README.md)

The first enumerator extends the lower layer to an inclusion-maximal square-free four-cube, deleting only incompatible copies in the upper layer. Each added lower edge causes at most one upper deletion. Since the original pair is optimal, each addition displaces an upper edge on the same active slot. Every slot multiplicity is preserved. Given the extended lower layer, the allowed upper layer must attain maximum cardinality. Start with all permitted upper edges and branch on the first intact square. Each branch deletes one of its edges while fixing the earlier alternatives to stay. This enumerates all minimum transversals of the remaining squares, using the independently tabulated transversal number to prune. The more elementary second computation enumerates pairs of maximal layer graphs. For any such pair A,B, their best compatible subgraphs have size

    |A| + |B| − |A ∩ B ∩ active|.

Every common active slot can keep either copy. Deleting one copy per clash preserves square-freeness, which proves attainability. Conversely extend each layer of any optimum independently to maximal square-free graphs A,B. Capping their slot occupancies produces slot counts at least as large coordinatewise as the original. Their sum cannot exceed the known optimum, so the capped vector equals the original vector. The second enumerator enumerates all possible sizes of the two maximal inputs, puts a larger one first and takes its stabilizer orbits under the hole-preserving isometries. It applies every such isometry back to the outputs. The two implementations share the upstream complete list of 140,088 maximal Q4 graphs and its edge ordering. Their distinct descriptions of every optimal **pair** give identical sets of slot vectors for all 64 labelled local masks, covering 16 isometry classes. A cell has between 1 and 10,000 different optimal slot vectors. [Transversal enumerator](patterns.cpp) · [Independent maximal-pair scan](paircheck.cpp) · [Orbit-by-orbit replay](audit.py) · [Comparison receipt](pairs.json)

## Two ways to use the tables

The SAT route starts from the bare two-layer physical model. The 896 first variables represent individual horizontal edges. Fixing the heavy edges projects the 1,792 coordinate-square restrictions to two horizontal clauses per Q7 square and a crossing clause wherever the heavy edges at both endpoints are present. Per-axis loss counters force exactly 85 of the 128 horizontal copies. An accepted assignment of these physical variables decodes to an actual graph. For cases 12 and 19, the new clauses recognize each cell's ternary slot word by a finite acyclic decision graph, with every true state requiring the child determined by the actual pair of bits at the next slot. Accepting paths are exactly the tabulated words. For the other five completed SAT cases, the cells each choose a four-direction count vector and a compatible tabulated word. Two sums across four cells must agree after complementing each of the four coordinates against 85. Auxiliary variables for the forward partial sums can always be filled from a compatible set of physical choices. The original cardinality counters are retained. [Fixed-mask clauses](../../phase63/nextfaces/fullpilot/model.py) · [Decision graph and signed clauses](solve.py) · [Exact four-direction sum](balance.py)

The integer route works with 112 orbit sums S, one for each light-edge slot orbit under the four translations preserving the heavy mask. These sums are over the four images of a real graph. The graph itself need not have any translation symmetry. Summing the physical capacities and the direction totals over these translations gives the integer rows in the checker. For a chosen saturated cell with physical slot indices j and any signed prices p, every translated graph supplies one of its admissible slot vectors v. Consequently

    sum_j p_j S_orbit(j) <= 4 max_(admissible v) sum_j p_j v_j.

The maximum is computed directly over that cell's full table with integer arithmetic. Combining such inequalities and the ordinary rows with nonnegative multipliers gives a total right side R and orbit coefficients c. The box integrality condition used here is simply 0 ≤ S_i ≤ u_i, with u_i equal to four times the physical slot capacity. Thus sum_i min(0,c_i u_i) is a lower bound. Its excess over R yields the six positive gaps above. A floating-point LP was used only to propose prices. The checker evaluates each certificate using signed integers and the actual tabulated vectors. The face bounds in dimensions five and six use the earlier cube extremal bounds, with budgets min(112,100+h) and min(264,240+h) for h holes. No floating-point inequalities are used to certify a rejection. [Discovery and exact checker](hull.py)

## Reproduction, controls and cost

Run from this directory in Linux or WSL using Python 3.10+, python-sat 1.9.dev25, GCC with C++20 and Lean 4.19.0. A Windows Lean executable under WSL additionally needs interoperable python.exe. The relative tree includes the stage-63 programs, the stage-56 baseline, its 682-edge witness, and the shared C and Lean certificate tools. Local discovery of floating prices additionally requires numpy and scipy. The three default replay commands are read-only.

~~~sh
python3 -B audit.py
python3 -B replay.py --lean /absolute/path/to/lean
python3 -B coverage.py
~~~

Replay rebuilds the complete physical formulas for the seven closed SAT rows, compares their projected square clauses with a separate diagonal scan, replays archived DRAT with the C checker, reconstructs LRAT, and checks the complete signed formula in Lean. The theorem names are Fixed64.Mask06.full_unsat, Fixed64.Mask12.full_unsat, Fixed64.Mask14.full_unsat, Fixed64.Mask19.full_unsat, Fixed64.Mask20.full_unsat, Fixed64.Mask24.full_unsat and Fixed64.Mask36.full_unsat. These proofs use Lean.ofReduceBool. The geometric coverage of the tables and the physical graph-to-enhanced-formula reduction use the two native computations and the mathematical proof above. The seven full propositional refutations are distinct from the six integer certificates. The latter now also have Lean integer contradictions and a coordinate-level transport theorem from physical graph bits, conditional on the indicated ordinary physical capacity rows and the completeness of two tabulated local restrictions. This includes case 35. [Six integer proofs and their physical interface](lean/README.md)

All eight masks have an actual 428-edge control graph with the indicated heavy holes and all four saturated directions at 85. The remaining three light directions are empty. Replay independently orients an attainable word in each cell, decodes the Q8 edge set, tests all 1,792 squares and checks both enhanced encoders with the physical assignment fixed. The 896-bit hex strings in cold.json encode these witnesses. The original 682-edge Minamoto graph passes both model families at its own direction counts; adding (0,8) creates five full squares and both models reject it. The original free A DIMACS hash is checked against the archived stage-56 manifest.

The four discovery jobs used 60.0378 CPU seconds including first C proof checks. Floating-price discovery and integer checks took 3.5154 CPU seconds. Independent maximal-pair testing used 7.640 CPU seconds. The complete cold verification of the formulas, controls, integer gaps, C and Lean checks used 36.549 CPU seconds. These four measured components sum to 107.7422 CPU seconds, excluding preliminary tests and development. Peak cold process memory was 931,376 KiB. The seven compressed refutations occupy 5,410,251 bytes. Raw search budgets refer to the requested number of conflicts. Timings, hashes and actual conflict counts are retained in the four pilot files, pairs.json and cold.json.

Optional discovery replay, with additional environment dependencies as indicated above:

~~~sh
python3 -B solve.py --ids 20 6 12 14 19 24 35 36 --budget 5000
python3 -B solve.py --ids 20 12 14 36 6 24 35 19 --budget 110000
python3 -B solve.py --ids 20 14 36 6 24 --budget 140000 --balance
python3 -B solve.py --ids 35 --budget 180000 --balance
python3 -B hull.py --discover
~~~

The public-dependency smoke test stages exactly 24 tracked input blobs from the public parent repository, the indicated current census files, and the new source and proof directories in an empty temporary tree. The pinned 216-row marked reference is checked locally inside censuscheck. [Manifest of parent paths, hashes and verified commands](portable.json) · [Final physical–hull bridge build](portable-bridge.json)

~~~sh
python3 -B portable.py --public /path/to/public/git/clone --lean /absolute/path/to/lean
~~~
