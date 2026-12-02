# Fixed heavy holes, with all 896 horizontal edge choices free

**Six of eleven sampled heavy-direction hole-mask orbits admit no 683-edge graph of profile $(88,85^7)$.** The eleven were drawn from the 41 surviving orbits of period-weight type $(4,4,6)$ in the stage-63 dual ledger. All six exclusions have complete physical decision formulas, independently C-checked refutations, and Lean refutations of the complete signed clause lists. Every horizontal edge in both seven-dimensional facets is a separate Boolean choice. Only the heavy-direction mask has the named translation periods. No period is imposed on the graph. This directory is a supplement to the frozen stage-63 work. [Verification manifest](verified.json)

| Index among the 41 | Index in the 3,731-row dual ledger | Quotient mask | Labelled masks per fixed period space | Tight 4-axis partitions | CNF variables | CNF clauses |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2913 | 0x10a26e1 | 2,304 | 1 | 22,826 | 45,604 |
| 3 | 2914 | 0x10a3269 | 1,152 | 3 | 36,654 | 73,236 |
| 9 | 2920 | 0x10b3449 | 2,304 | 1 | 22,826 | 45,604 |
| 10 | 2921 | 0x10c26e1 | 2,304 | 1 | 22,826 | 45,604 |
| 13 | 2924 | 0x1188c1b | 1,152 | 1 | 19,986 | 39,956 |
| 27 | 2938 | 0x128c84d | 1,152 | 2 | 28,058 | 56,228 |

The six orbits contain 10,368 labelled hole masks for one fixed period space and 725,760 across its 70 conjugates, with the heavy axis held fixed. This count uses the exact-period orbit sizes from the rank-two census. Of the other 35 orbits in this 41-row ledger, local indices 6, 23, 26, 35 and 37 returned UNKNOWN at their recorded budgets. The other 30 were not probed. No 683-edge witness was found. The staged sample included two cases with exceptionally small directional loss budgets, the maximally loose case 37, and several tight four-axis partitions. The budgets were increased only on selected samples. [Rank-two census](../../rank2/RANK2.md) · [Dual ledger](../../rank2/DUAL.md)

## Equivalence with a physical graph

The chosen heavy axis is bit 7. The forty missing heavy edges are the pullback of the ten marked quotient points under the linear map from seven bits to five bits whose columns are 1, 2, 4, 7, 8, 16 and 25. Its kernel is exactly $\{0,15,113,126\}$. The other 88 heavy edges are fixed present. The first 448 variables enumerate all edges of the lower $Q_7$ by direction and then by lower endpoint. The next 448 use the same order in the upper facet.

Inside each facet, one negative four-literal clause forbids each of its 672 physical squares. Each of the 448 horizontal slots also determines a square crossing the heavy direction. If both endpoints of the slot have their heavy edge, the two horizontal copies cannot both be selected. Such a slot has capacity one, and its loss indicator is true precisely when both copies are absent. A slot incident to a heavy hole has capacity two, with one unit of loss for each absent copy. This accounts for all $672+672+448=1792$ squares and yields an identity for each light direction: selected horizontal copies plus losses equals the sum of the 64 slot capacities.

For each of the seven light directions the two sequential counters impose loss **exactly** equal to the direction's slot capacity minus 85. A counter variable for position $(i,j)$ can be valued by whether the first $i$ signed loss terms have at least $j$ true terms. Conversely its forward implication clauses force a contradiction whenever the at-most bound is exceeded. The second counter applies the same rule to the complemented loss terms. Thus every graph with the fixed heavy mask and these direction counts extends to a satisfying assignment of the bare formula, and every satisfying assignment directly describes a square-free graph with exactly 683 edges. [Physical encoder](model.py)

For the accelerated formulas, partition the 128 heavy positions by a subset of two, three or four light axes. The cells contain all the horizontal edges in those directions exactly once. If the sum of the already checked two-layer capacities for the cells equals $85$ times the number of axes, every cell must attain its own capacity in a feasible graph. Adding the associated exact local loss equations therefore preserves both directions of the equivalence. In all six closed formulas the added equations come solely from the four-axis partitions shown in the table. The proof route uses these local capacity upper bounds and the physical argument above. The Lean theorem for each row separately verifies UNSAT of the individual full signed formula using `Lean.ofReduceBool`. This supplement supplies no Lean theorem quantifying the entire graph-to-formula reduction over these six masks. [Independent capacity computation and general reduction](../../localproof/README.md)

## Controls, cost and replay

Independent diagonal enumeration checks, for every sampled row, the complete set of projected raw square clauses against all 1,792 physical squares. The shared 682-edge witness with its actual directional counts passes both this model and the original stage-56 adder model. Adding the edge $(0,8)$ creates five squares and both models reject the resulting graph even at its actual counts. The stage-56 standalone A hash is regenerated. At every sampled heavy mask, a square-free graph using only even lower endpoints in the bottom facet gives a second positive test at its observed counts; a second test graph meets the exact A counts and is rejected for having full squares. [Stage-56 profile model](../../../phase56/decision-a/README.md)

The four discovery batches took 0.6548, 17.2888, 21.7280 and 51.7304 CPU seconds including proof generation and first C checks. Their sum is 91.4020. The separate C/LRAT/Lean verification stages took 34.26056 CPU seconds, for 125.66256 CPU seconds together. The highest observed individual Lean process reached 1,088,384 KiB. The six compressed refutations total 5,293,618 bytes. Each stored SHA-256 covers the complete DIMACS, compressed proof, decompressed proof and replayed LRAT. The requested Glucose budgets are recorded per row; the solver's actual conflict counts can exceed those requests.

Run the following from this directory with Python 3.10+, python-sat 1.9.dev25, GCC and Lean 4.19.0 on Linux or WSL. On WSL, Windows Lean also requires `python.exe` on the WSL path.

```sh
python3 -B verify.py --lean /absolute/path/to/lean
python3 -B model.py 3 --emit /tmp/q8-fullpilot3.cnf
```

The first command rebuilds all eleven tested formulas and controls and replays all six archived refutations, with no search to rediscover them. To emit the exact fixed-hole formulation without the accelerated constraints, append `--bare` to the second command. To reproduce the search timings and statuses separately, run:

```sh
python3 -B probe.py --budget 5000 --ids 3 27 23 26 37
python3 -B probe.py --budget 130000 --ids 3 27 23 26 37
python3 -B probe.py --budget 110000 --ids 2 6 9 10 13 35
python3 -B probe.py --budget 260000 --ids 6 10 35
```

