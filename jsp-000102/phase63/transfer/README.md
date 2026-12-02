# Heavy crossing positions in direction profile A

Let the 88-edge axis be last. An address in the seven-cube is a **hole** if the corresponding heavy edge is absent. There are 40 holes. The translation periods of the hole set form a vector subspace of the seven-bit words under XOR. The two horizontal seven-cube graphs may be chosen separately.

**Result.** In an A graph with no square, the period space has dimension at most two. Further, the hole mask and its translate by any vector of weight one or two differ in at least four positions. For a fixed set of five light coordinates there is also a family of 849,346,560,000 excluded labelled masks obtained by four independent choices, without a periodicity requirement.

## From a physical graph to the finite covering

A set invariant under a space of dimension three is a union of eight-point cosets. A larger space would have order divisible by 16, which does not divide 40. Thus the period space is unique and the mask chooses five of its sixteen cosets. The number of possible spaces is (127·126·124/(7·6·4)=11,811). Only translations and permutations of the seven coordinate axes act on the cube. No arbitrary linear change of basis acts on a physical graph here. The primary generator orders the least elements of successive basis cosets. The independent replay checks the stabilizer of each space by all coordinate permutations, checks disjoint orbits, recovers the full period space of each representative from the physical mask, and covers all 4,368 quotient subsets for each space. This yields 43 space classes, 2,619 mask classes, and 51,590,448 labelled masks. [Generators](periods.py) · [Independent coverage and certificate replay](audit.py)

Fix a set of (d) light axes. The parallel cells on those axes partition all edges in the selected directions. Across both layers the required sum is (85d). Each cell allows all pairs of square-free horizontal layers, except that both copies of a slot cannot be present when its two crossing edges are present. Its maximum number of horizontal edges for a fixed local hole set is (H_d). There are 22 three-dimensional and 402 four-dimensional mask classes. The entries were computed by Boolean optimization and independently by maximal lower layers and an exact minimum transversal for the opposite layer. The alternative computation does not need an external cube bound. For two dimensions, the capacity is four at the empty mask and six at any nonempty mask. [Local capacity data and two independent optimizers](../localproof/README.md)

| First failed test | Unlabelled masks | Labelled masks |
|---|---:|---:|
| One light axis | 767 | 17,214,288 |
| Two light axes | 1,753 | 29,976,240 |
| Three light axes | 0 | 0 |
| Four light axes | 90 | 4,141,200 |
| Passed these tests | 9 | 258,720 |

For each of the nine survivors every translation orbit of horizontal slots has size eight. Set (U_O) to the sum of the actual two-copy occupancies in that orbit. The sum of the eight variables in each light direction is 85. Their upper bounds are eight if both endpoints of a slot have crossing edges, and sixteen otherwise. For a fixed cell, sum its valid inequalities over the eight translations, counting multiplicity even if a translation stabilizes the cell. The coefficient of (U_O) is the number of slots of the cell in (O), and the bound is eight times the local capacity. In dimensions five and six, two bounds come from the two separate layers and the whole upright cube, giving (min(112,100+h)) and (min(264,240+h)) for (h) holes. These use established extremal numbers 56,132,304. An integer nonnegative combination and the slot box bounds give a strict contradiction on eight survivors. Discovery used SciPy, but no floating-point result or optimizer is needed by the audit. [Signed certificates](dual.json) · [Lean replays](matrix-lean.json)

The last mask has 13,440 labels. In coordinates 0 through 4 the four translated cells all have a hole set isometric to the ten vertices numbered 5,9,12,13,14,16,17,19,20,24. Gluing two five-cubes with these crossings allows exactly 106 horizontal edges. At 107, one layer must have at least 54. A least-used direction in that layer yields two four-cubes with at least 44 edges together. The smaller has at least 20, the larger at least 22, since the four-cube maximum is 24. Enumerating the complete layer choices and all independent crossing positions gives 105,342 anchored words. For each word all 960 placements of the prescribed missing crossings were tested. The second layer can be any subset of the available slots hitting every remaining full square with at least one deletion. Two independent programs reject all 101,128,320 placements. The independent one constructs the lower-dimensional catalogues starting at all 4,096 subsets of the twelve three-cube edges, and verifies a 106-edge horizontal witness and a different 107-edge positive control. [Four explicit local isometries](exceptional.json) · [Independent enumerator, sharp witness and controls](../global/audit107.py) · [Single-formula propositional certificate](../localproof/mask107.drat.gz)

The physical direction sum 425 now exceeds the four-cell upper bound 424. Independently choosing any of the 960 equivalent local masks on each of the four disjoint base cells gives (960^4=849,346,560,000) different labelled 40-hole masks on the same fixed five axes. Their two horizontal layers are unrestricted. The family can overlap the periodic exclusions.

## Lean scope

The last chart also has a direct theorem on a physical eight-cube graph. `Exceptional63.excludes` takes no local capacity hypothesis. It maps every local face and horizontal slot through the four five-coordinate isometries and uses the LRAT-backed `MaskBridge63.max106`. `FourOrbits63.excludes` allows the four five-cube isometries to be chosen independently. [Clean build and full axiom output](EXCEPTIONAL-LEAN.md) · [Four independent isometries](FourOrbits63.lean)

The five-direction total of 424 is attained. The archived graph on Q8 has direction counts 88,80,80,88,88,0,0,88 and exactly the exceptional 40 heavy holes. Its 512 edges occupy 124,552,316,800,0 squares at the respective occupancies zero through four. The independent edge checker and the kernel theorems `Sharp51263.free` and `Sharp51263.sum424` verify the example. [Raw edge list](sharp512.edges) · [Lean source](Sharp51263.lean) · [Cold check](sharp-kernel.json) · [Full four-cell theorem](FOUR-ORBITS.md)

`Transfer63.orbitPrice` sums physical face inequalities across translations. `Parallel63.physicalPartition` checks the partition for every subset of light coordinates; `Parallel63.excluded` applies the tabulated capacities to 2,610 actual normalized masks, with those local physical bounds as hypotheses. The eight `PeriodCaseNNNN.impossible` theorems refute the exported integer matrices. `Transfer63.requiredCell` checks the 425/424 obstruction on physical slots. `Short63.unitGap` and `Short63.diagonalGap` use actual one- and two-direction blocks. Coverage by cube isometries and the identification of the eight matrix inputs with particular projected graph inequalities are independently verified native computations with the derivation above. The main rank bound combines these pieces. A single end-to-end Lean theorem from an arbitrary square-free edge list is still open.

```sh
python3 -B periods.py
python3 -B screen.py
python3 -B lean_data.py
python3 -B audit.py
python3 -B exceptional.py
python3 -B ../localproof/replay.py
python3 -B ../global/audit107.py
python3 -B replay_matrices.py --lean /absolute/path/to/lean-4.19.0/bin/lean
```

The first five commands and the matrix exporter need only the Python standard library. The C++20 replays require g++. For discovery, `local.py` uses python-sat, and `dual.py` uses SciPy. `refine.py`, `refine4.py` and `pricer.cpp` record an exploratory separation using nonnegative three- and four-cube slot prices. Those tests left the final case feasible in their relaxation. The cutoff at 106 comes from the five-cube test.
