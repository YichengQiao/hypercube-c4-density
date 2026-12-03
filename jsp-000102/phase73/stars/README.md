# Star replacements in any hypothetical 683-edge graph

Fix a square-free 683-edge graph. This result uses the reported unrestricted eight-cube upper bound of 683 as an explicit hypothesis. It does not use a lower bound on the size of any single direction. An inclusion-maximal graph alone need not be optimal under star replacement.

## Physical exchange

Fix a set of normal directions and an arbitrary set $T$ of cube vertices. In each component on the remaining directions, change only interior edges touching $T$, keeping the component square-free. Delete every selected normal edge incident with $T$. This gives a square-free graph. A square using two interior directions is checked by the component condition. Two normal directions see only deletions. A square of mixed type with a new interior edge has a normal edge deleted at one of that edge's endpoints. Therefore the gain in interior edges cannot exceed the number of selected normal edges incident with $T$.

For a pair of normals there are four six-dimensional cells. Fix the other six bits. At the resulting root in each cell, let $r_b$ be the largest possible increase in interior degree allowed by changing just that root's star. For any subset of these four roots, choose maximizing stars in the corresponding cells. The sum of their $r_b$ is at most the number of selected sides of the normal square incident with that subset. In particular the sum is at most three, and a root with gain two forces both adjacent normal edges. Two such roots at one site are impossible. With a single normal the two gains sum to at most one. The subset inequalities are exactly Hall's conditions for assigning the gain units to distinct incident selected sides. This defines a filter on relative alignments, even before other edges between the cells have been chosen.

## Lean boundary

`Stars73.spliceFree` and `Stars73.accounting` use the original `Full62.Graph` and `Full62.free`, with undirected edge address eight times the smaller endpoint plus the axis. Each edge is counted from its even endpoint. `Stars73.improvement` proves the physical inequality for any alternative graph that is internally square-free and unchanged off the touched interior edges. `Stars73.subsetRule` additionally requires that no two selected roots are interior neighbors, and sums the actual interior degrees on those roots. `Stars73.singleRule` gives the single-vertex bound explicitly. Their hypothesis `Stars73.Upper683` concerns all square-free graphs. The selection of maximizing alternatives, the four-cell and Hall consequences above, the numerical census and the SAT projection are outside these formal statements.

To build in a fresh directory with Lean 4.19.0, from this directory run

```sh
w=$(mktemp -d)
cp ../../phase62/global/Full62.lean Stars73.lean "$w/"
(cd "$w" && export LEAN_PATH=. && lean -o Full62.olean Full62.lean && lean Stars73.lean)
```

The Windows verification of `Stars73.lean` with the existing upstream object took 1.750 CPU seconds. The subset theorem reports only `propext` and `Quot.sound`. The single-root theorem additionally reports `Classical.choice`.

## Gain census and optional full SAT test

At a root $v$, build a graph on interior directions. Join $i,j$ when the two opposite legs of their square at $v$ are both selected. Replacing the star keeps all interior squares free exactly when the replacement is an independent set. The local gain is its independence number minus the original interior degree.

`python3 -B prices.py` enumerates all 64 star masks for each of the 32,768 possible six-direction conflict graphs, then scans every vertex of every atlas representative. For an entry in `prices.json`, the fields are edge count, numbers of roots of gain one and two, class count and labelled mass. Inputs are the new 130-edge atlas and the 131/132-edge phase64 catalogues. No row is discarded based on gain alone. The computation took 2.339 CPU seconds.

| Edges | Classes | At least one positive gain | At least one gain of two |
|---:|---:|---:|---:|
|130|1,311,829|971,228|38,251|
|131|12,114|10,285|0|
|132|122|0|0|

For the unrestricted star use all eight directions. No such gain can be positive. `starcnf.py` adds the single-vertex condition to the complete phase73 profile-A model without changing its inherited assumptions or its physical variables. For each root, 28 auxiliary variables are equivalent to conjunctions of the two corresponding opposite legs. For every nonempty direction mask of size $s$, a clause requires either a conflict in that mask or at most $8-s$ absent incident edges. The empty mask imposes nothing. We forbid the appropriate positive threshold of a totalizer on negated incident literals. A totalizer always forces a reached threshold and admits the simultaneous exact-threshold assignment, so these clauses encode the condition in both directions. The selected star is itself independent by the original square constraints.

Use Python 3.11+, python-sat 1.9.dev25 and the base decision dependencies under Linux or WSL. The price scan also needs g++ supporting C++20.

```sh
python3 -B prices.py
python3 -B starcnf.py
python3 -B starcnf.py --emit /tmp/stars-A.cnf --solve
```

The default model check rebuilds the deterministic DIMACS and tests every graph on the three-cube against an oracle grouping physical graphs by equality away from each vertex. Among 4,096 graphs, 2,902 are square-free and 50 pass every star condition. The last command reruns the two bounded solver probes.

The resulting DIMACS has 136,712 variables, 743,728 clauses and 17,816,033 bytes. Its SHA-256 is `3161f014f6b80dba607ea474ce7fb2c0d6f494708c2c014400fce9f6fba81134`. Both runs returned **UNKNOWN** with a requested budget of 80,000 conflicts each. CaDiCaL 1.9.5 used 80,000 conflicts in 24.994 CPU seconds and Glucose 4 used 82,838 conflicts in 33.904 CPU seconds. The entire probe including generation took 61.484 CPU seconds with a peak RSS of 384380 KiB. The conflict budgets are requests. There is no refutation or 683-edge witness from these probes.

