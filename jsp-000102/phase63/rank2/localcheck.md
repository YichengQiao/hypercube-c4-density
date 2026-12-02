# Independent audit of the 107-edge threshold for periodic ten-hole masks

All 179 orbits in the rank-two local input have been checked. Exactly 119 orbits, representing 91,440 labelled hole masks, have horizontal capacity at most 106. Each of the remaining 60 orbits, representing 43,968 masks, admits a directly checked 107-edge horizontal pair. The equality or size of the optimum above or below this threshold is left open by this audit. [Per-orbit records and normalized witnesses](localcheck.json)

| Hamming weight of the nonzero period | Orbits at most 106 | Labels at most 106 | Orbits with a 107-edge witness | Labels with a witness |
|---:|---:|---:|---:|---:|
| 1 | 26 | 21,760 | 1 | 80 |
| 2 | 56 | 37,280 | 12 | 6,400 |
| 3 | 19 | 20,480 | 24 | 23,200 |
| 4 | 16 | 11,200 | 14 | 10,640 |
| 5 | 2 | 720 | 9 | 3,648 |

For each nonzero translation $t$, the audit constructs its 16 pairs $\{x,x\mathbin{\oplus}t\}$ and chooses all five-pair subsets. A ten-set with two distinct nonzero periods would be a union of four-point cosets. Hence there are exactly $31\binom{16}{5}=135408$ labelled sets, each with a unique period. The audit generates the full group of 3,840 signed coordinate permutations, expands each supplied representative to its orbit, and strikes every labelled mask exactly once. Each positive witness is carried back to the recorded representative and enumerated on both sides of the physical six-cube. It has 107 horizontal edges, 22 prescribed crossing edges and no complete square among the 240 coordinate squares. The witness columns in the receipt are the lower, upper and total horizontal count, with horizontal edges indexed by direction and then lower endpoint.

The independent decision formula uses the 160 actual horizontal edges. Relative to the maximum usable slots, a horizontal edge whose two endpoints have intact crossing edges can contribute at most one copy. Its sole loss indicator is true when both copies are missing. At other slots each missing copy contributes a loss. Requiring at least 107 horizontal edges is exactly an at-most constraint on the sum of these losses. All horizontal and crossing squares are constrained directly. Glucose 4 found 114 refutations within a requested budget of 60,000 conflicts per row. Its actual conflict counts ranged from 745 to 64,674. For every such row the program regenerates DIMACS and DRAT, checks the entire proof with the independent C verifier, then retains the hashes. The default replay regenerates these proofs from scratch. The earlier local Lean model formalizes this method for its one specified mask. The 119 negative rows of the present audit are native finite results. [Slot encoder](../localproof/encoder107.py) · [Independent verifier](localcheck.py)

The other five negative local IDs are 94, 125, 130, 136 and 167. For these and an overlapping systematic sample, another computation generated all dense bottom layers via an independent lift from $Q_3$ to $Q_4$ and then $Q_5$. One side of a pair reaching 107 has at least 54 edges. The catalogue outputs 103,483, 1,817 and 42 candidate representatives with 54, 55 and 56 edges. Full isometry orbits of the hole masks cover the choice of coordinates for orienting these representatives. For each such placement the opposite layer is constrained only by the physical masked edges and the exact four-edge hitting problem on full squares. The program checks every one of the $105342\,|\mathrm{Orb}(H)|$ pairs for each of the 16 selected negative classes. Eleven of these classes additionally have a C-verified DRAT. The wrapper compiles the independent full implementation and shares its fixed catalogue across masks. [Coverage and geometric census](../global/AUDIT107.md) · [Batch implementation](localcheck.cpp)

From `jsp-000102/phase63/rank2`, run the following with Python 3.10+, GCC/G++ supporting C++20, and `python-sat==1.9.dev25` for the default proof-generation path:

```sh
python3 -B localcheck.py
```

The archived full run took 0.4027 CPU seconds for isometry and graph verification, 43.6650 for the independent SAT and C replay, and 26.6860 for the dense-census checks. Its process peak was 175,724 KiB. A second mode, `python3 -B localcheck.py --all-cpp`, applies the geometric search to every negative row and uses no Python SAT package. Its result for the 16 archived cases was exercised in the default run. Only the default full run is metered in the receipt.

