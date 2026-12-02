# Joint eight-direction search for the 683-edge A profile

**Every one of the 56 ways to hold three complete coordinate directions of the original one-square example fixed has minimum four-cycle count exactly one**, when the eight labelled totals are kept at their original A values. The other five direction columns, comprising 640 physical edge variables, may be replaced arbitrarily and simultaneously. The original graph attains the minimum on every board.

Two further physical starting graphs, the 22-square control and the new 11-square control, give a version with a movable heavy axis. For each, if a square-free graph has 683 edges and the A multiset (one 88 and seven 85s), then at least six of its direction columns differ from the starting graph. This holds also after any simultaneous cube isometry, since all 56 masks and every compatible position of the 88 direction were checked. The physical search produced no square-free A witness.

## Physical near-examples

Here D counts squares of even occupancy, including empty and full squares, and Z counts empty squares. A full square is one four-cycle. The archived phase-56/57 one-square example has D=7 and Z=0. The general necessary tests D≥53 and Z≥9 for a square-free 683-edge graph guided the search. Each saved 683-edge graph has exactly the A direction counts. All eight crossing indicators in each one are non-unate according to a direct transition count.

| Edge list | D | Z | Four-cycles | Further conditions checked |
|---|---:|---:|---:|---|
| `source-one.edges` | 7 | 0 | 1 | Original reference |
| `source-twentytwo.edges` | 89 | 1 | 22 | Stage-61 reference |
| `best-z0.edges` | 55 | 3 | 6 | Every Q5, Q6 and Q7 obeys its edge ceiling |
| `best-z9.edges` | 67 | 9 | 11 | Every Q6 and Q7 obeys its edge ceiling. One Q5 has 57 edges |
| `capped-A.edges` | 69 | 9 | 12 | Every Q4 through Q7 obeys its ceiling. Five Q3s have ten edges |
| `allcaps-A.edges` | 117 | 9 | 18 | Every Q3 through Q7 obeys its ceiling |

The ceilings used for Q3 through Q7 are 9, 24, 56, 132 and 304. The last example has square occupancy histogram (9, 248, 90, 1427, 18). It shows that the A counts, D≥53, Z≥9, all eight non-unateness tests and the edge ceilings on every proper coordinate face of dimensions three through seven can hold simultaneously in a graph with full squares. This is a control for those necessary filters. It gives no lower bound of 683 for the square-free problem. [Physical checks and all face extrema](audit.json)

The heuristic made one same-direction deletion and addition per move. It could choose any of the eight directions, including the crossing direction, on each step. An acceptance score combined the actual full-square count with deficits in D and Z. The three starting points were an earlier one-square example, the stage-61 22-square example, and a square-free 682-edge graph whose direction vector was first adjusted to A. Each source is included byte for byte. Random seeds 62001, 62002 and 62003, 240 restarts per source and 20,000 proposals per restart gave 14.4 million proposals. Both displayed walk incumbents descend from the one-square source. The other two starts reached respectively 14 and 13 full squares with D≥53 and Z≥9. The 11-square example beats the stage-61 negative control while meeting both D and Z thresholds. It has more squares than the one-square example, which misses both thresholds. These comparisons concern the stated examples. [Walk log](search.json) · [Original one-square graph](../../phase59/construction/source/one-square.edges) · [Stage-61 graph](../../phase61/layers/A-with-squares.edges) · [Square-free starting graph](source-legal.edges)

`nearby.py` tests all 29,105 single same-direction exchanges of `best-z9.edges`. Of those producing D≥53, Z≥9 and obeying the Q5, Q6 and Q7 ceilings, exactly one has 12 full squares and the others have more. That unique exchange gives `capped-A.edges`. Among all 29,105 exchanges from this new graph satisfying the same conditions, the minimum remains 12. A separate tabu walk scored violations on every face of dimensions three through seven and produced `allcaps-A.edges`. The caps in this walk were search criteria. Exhaustiveness is asserted only for the single-exchange checks and the whole-column certificates below. [Exchange counts](nearby.json) · [Higher-dimensional face search](allcaps.json)

## Why the whole-column exclusions hold

Fix a template, let T be the open axes and fix every edge outside T. A full square contained in two frozen directions survives. For an open direction i, form a graph on its 128 edge positions. Link two positions if their two i-edges are opposite sides of a square whose two other sides are already selected in a frozen direction. Every selected pair of linked positions creates a full square. A matching of size m therefore forces at least max(0, m − (128 − nᵢ)) full squares when the i-column has size nᵢ. These classes of squares are disjoint across different i and from fully frozen squares, so these contributions add.

For some boards the matching bound is zero. The archive supplies integer weights for individual square inequalities and column capacities, with common denominator L=1,048,576. Write y(q)≥0 for a square weight, c(i)≥0 for a direction weight, and u(e)=c(i)+∑y(q), summed over squares containing e. If a candidate has column counts nᵢ and at most F full squares, the following holds:

```text
683 L ≤ 3∑y(q) + ∑nᵢ c(i)
        + ∑ over free edges of max(0, L−u(e))
        + ∑ over selected frozen edges of (L−u(e))
        + F max_q y(q).
```

To derive it, charge each selected edge its incident square weights and its column weight, then account for L minus that charge. Each square contains at most three selected edges except that a full square contributes one extra copy of its weight. The frozen correction keeps its sign. The verifier reconstructs all 1,792 weights' physical locations, recomputes the right-hand side in integers and, on each board, also constructs matchings using independent breadth-first augmenting paths. The LP solver was used only to find weights.

| Template | Five-open-axis boards excluded for the original heavy direction | Five-open-axis boards excluded for *every* compatible heavy direction | Extra integer price vectors |
|---|---:|---:|---:|
| Original A one-square | 56/56 | 23/56 | 41 |
| Stage-61 22-square | 56/56 | 56/56 | 8 |
| New six-square | 56/56 | 53/56 | 19 |
| New eleven-square | 56/56 | 56/56 | 9 |

With the original labelled A totals, all boards of smaller size are covered by containment in five-direction boards. If the heavy axis may move and the original heavy axis is frozen, the heavy position is determined. Otherwise the verifier checks every open axis as the possible heavy position. Positive entries for individual positions on the other boards also remain valid. The exact bounds are in [the independent ledger](verified.json). Releasing six or more whole columns remains outside the complete exclusion. These templates and their isometries constitute a restricted family of possible agreements with a graph.

## Independent replay and resource use

In this directory run the following with Python 3.10 or later. The default requires only the standard library and reads the original edge pairs and integer price vectors. It independently counts four-cycles through common neighbours and checks their equality with the physical face count. No numerical optimizer, SAT library, old archive or network access is required.

```sh
python -B replay.py
```

A clean-directory replay on Linux took **0.561 CPU seconds, 0.562 elapsed seconds and 23,848 KiB peak RSS**. The list of inputs and their hashes is in [the cold receipt](cold.json). Optional `python3 -B replay.py --walks` on Linux/WSL additionally uses G++20 to repeat the two recorded construction runs. The main walk used 4.898 CPU seconds, 5.943 elapsed and 128,444 KiB peak including compilation. The face-cap walk used 3.172 CPU seconds. The price discovery used 4.289 CPU seconds; it can be repeated in the research tree with `python3 -B prices.py` using the SciPy environment in phase 9. The independent checker uses none of this floating-point machinery.

A separate exploratory SAT repair process with a 120-neighborhood schedule and conflict limits was stopped manually after **128.70 CPU seconds**. It yielded no checked result before interruption. A conflict limit did not control its full process time. The optional `repair.py` entry now enforces a wall-clock limit on a child process and defaults to one neighborhood. The one-board control returned UNKNOWN from its conflict budget in 0.031 CPU seconds. No neighborhood exclusion or claimed witness relies on this experiment. Initial shorter walk calibration and a failed higher-face walk preceded the reported runs.
