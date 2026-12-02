# Eight fixed directional counts on the physical cube

**Status: OPEN.** A denotes the profile `(88,85,85,85,85,85,85,85)`. The standalone formula describes every labelled square-free graph with those counts in that order. Every graph with this multiset has a cube-isometric image satisfying the chosen order, since directions can be permuted. Ties are interchangeable. The seven 85-edge columns are unrestricted, as are all vertex degrees and all legal square occupancies. The fixed counts sum to 683. No degree, symmetry-stabilizer, repair-distance, or inherited numerical bound is required by the standalone encoding. The supplemental formula uses the earlier project deductions. B and C are separate profiles.

## Encoding and both directions of equivalence

For every vertex `x=0,…,255` in order, and bit `i=0,…,7` in order with `x_i=0`, create the next positive variable for edge `(x,x xor 2^i)`. These are exactly 1,024 distinct unit edges. For each pair of different bits and each assignment to the six remaining coordinates, put the disjunction of the negations of its four edge variables into the formula. This gives 1,792 clauses. In a closed four-step cube walk every axis is used an even number of times. A simple four-cycle uses exactly two axes twice each. Consecutive uses of the same axis would immediately repeat a vertex, so they alternate. Its four edges are exactly one of these coordinate squares.

Count each group of 128 edge indicators in weighted binary buckets. A compressor takes two or three Boolean inputs and outputs their parity in the same bucket and a carry (at least two) in the next bucket. For each possible bit assignment, one clause forces each output to its truth-table value. The numerical invariant is the input sum equals the low bit plus twice the carry. Successively compressing leaves one bit per nonempty weight. All eight bits per axis are fixed, including high zero bits. The 64 final unit clauses impose the stated counts. A physical graph determines the unique counter extension and satisfies the complete formula precisely when it has all the required direction counts and zero four-cycles. Conversely restricting a satisfying assignment to variables 1 through 1,024 recovers its edge list. [Deterministic generator](model.py) · [Frozen standalone DIMACS](type-a.cnf.gz)

| Instance | Variables | Clauses | Plain DIMACS bytes |
|---|---:|---:|---:|
| Standalone physical A | 3,056 | 17,664 | 398,805 |
| Ordered phase-43 instance with A pinned | 152,385 | 804,716 | 23,303,348 |
| Previous row plus 28 redundant pair-parity equations | 154,149 | 811,800 | 23,469,325 |

The standalone plain SHA-256 is `ecbeb0211d8b04ef770885dd832bc74c6c45c8b23a975bba771c2c88403ce9f4`. The first strengthened formula appends 64 unit clauses to the known 152,385-variable phase-43 formula, whose direction columns are in descending order. Its plain SHA-256 is `de710b7818c3f7ea4876b4dc5640dcdeea4b965ad5e161cc5037ce61d9e8767f`. Its forward implication inherits the earlier validity statements about that parent. The standalone model provides separate coverage of the same requested profile. [Bit numbers and sizes](models.json) · [Old ordered model and assumptions](../../phase43/decision/README.md)

## Independent checks and a parity consequence

The checker reconstructs physical edges by scanning all unordered vertex pairs, reconstructs the squares from opposite corners and two common neighbors, and verifies the complete set of 1,792 negative clauses in the saved DIMACS. For Q3 it checks all 4,096 physical selections against the formula at the selection's own directional counts, tests a wrong count bit on every square-free selection, and checks all 125 possible ordered direction-count vectors by existential SAT. Exactly 91 profiles occur. The pinned Minamoto 682-edge witness extends to a satisfying assignment at its real counts `(82,86,82,86,88,84,86,88)` and is rejected by A's count units. Adding edge (0,8) produces 683 edges and five full squares, detected even at its actual counts. A separate constructed 683-edge negative control meets A's counts exactly and has 940 full squares. [Physical SAT audit](audit.py) · [Checked results](controls.json)

Let `e_ij` be the number of even-occupancy squares on axes i,j. The 64 such squares partition the i- and j-direction edges, since each edge in either direction belongs to exactly one of these squares. Consequently `e_ij ≡ n_i+n_j (mod 2)`. Under A precisely the seven pairs involving axis zero have odd `e_ij`. If a toggle set with directional counts `t_i` repairs the target to all-odd squares, all `n_i+t_i` have the same parity. The support of the odd `t_i` is therefore either the 88-edge axis alone or the seven 85-edge axes. This holds at every repair distance. The optional third formula appends these 28 physical face parity constraints, with SHA-256 `ccf4f390b14ad1396a0b69ede3cb40da8f000b6325a2471f23a451264a44243e`. [Optional overlay](parity_overlay.py) · [12,288 dimension-three directional pair tests](directions.py)

The Lean 4.19.0 kernel checked the four-entry truth table, the XOR identity for arbitrary lists of four-bit rows, and its specialization to even list length. The three theorems use no axioms. The application to the 64 real squares per direction pair uses the physical counting proof above. Lean does not currently certify unsatisfiability of the standalone A formula. [Kernel source](FacetParity.lean)

## Replay

From this directory with Python 3 and PySAT (python-sat), run the following commands. Model generation and the parity identity require only the Python standard library. For the optional parent-based instances retain the phase-43 decision directory. The 682 controls expect the pinned Minamoto input at the project verification path.

```sh
python -B model.py --emit /tmp/q8-A.cnf
python -B model.py --phase43
python -B parity_overlay.py
python -B directions.py
python -B audit.py
lean -j 1 FacetParity.lean
python -B probe.py
python -B probe.py --model compact --budget 20000000 --seconds 60
python -B probe.py --model parity43 --budget 20000000 --seconds 60
```

The two initial 8,000-conflict requested-budget probes returned UNKNOWN. Glucose4 used 8,047 conflicts on the standalone formula, MiniSat22 used 8,000 on the phase-43 formula. A conflict budget can be exceeded between solver checks. A time limit signals interruption. A terminated proof-free run closes no A-profile branch. There is no empirical prediction of proof size or time to a complete answer. [Initial probes](probes.json)

Two further single-threaded probes used separate fresh processes, a 60-second search timeout and a ceiling request of 20 million conflicts. Both reached the time limit and returned UNKNOWN. Glucose4 searched the standalone A instance for 59.344 CPU seconds (60.014 elapsed), recording 3,116,079 conflicts and 112,645,005 propagations. Its peak Windows working set was 85,827,584 bytes. MiniSat22 searched the strengthened pair-parity model for 59.422 CPU seconds (60.013 elapsed), recording 544,986 conflicts and 773,699,055 propagations. Peak working set including formula generation was 285,577,216 bytes. These runs supplied neither a 683-edge witness nor a checked UNSAT proof. The set of A solutions remains undecided. [Standalone run](compact-60s.json) · [Strengthened run](parity43-60s.json)
