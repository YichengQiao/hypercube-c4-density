# Crossing count 13 with two or three vertical edits

This is the final test for $D=57$. It requires [the previous reduction](../../phase89/), [flat exclusion](../flat/) and [one-edit exclusion](../one/). No direction quotas are imposed. The single-file Lean proof chooses a least pair $(z,n)$ among **all** distance-15 all-odd sources and all directions of incidence 13. In the physical labels below, an edit numbered $8x+i$ toggles the undirected edge from $x$ to $x+2^i$, with bit $i$ of $x$ clear. Direction 7 is the chosen direction after a common permutation of axes.

## Enumerating the supports

Let $A,B$ be the repair lists in the two facets of sizes $n\le m=15-z-n$. In a size tie, take $B$ to have the smaller horizontal defect weight $b$. By strict copying $2\le n\le6$. The horizontal weights add to 44. Each horizontal edit has six horizontal square incidences. A word of length $l$ and weight $w$ has total cancellation $3l-w/2\le\binom l2$ since each edge pair can share at most one square. The small-layer weight is therefore at least 10, 12, 12, 10 or 6 for sizes two through six. We raise the last two bounds to 16 and 18 by explicit empty-bank tests. The seed weight is at least $44-6n$, hence at least 8. Only lengths six and seven could give weight 8. The extra replay checks these and the remaining length-six weight-6 bank. Run **both** commands below to include these checks.

Use the [minimum-loss list generator](../../phase81/axis/upper.cpp) for $B$. An endpoint has edit degree at most four by star switching. Adjacent degree-four vertices must be linked by an edit, since switching both otherwise shortens the repair. These restrictions are inherited by subsets. Canonicalizing $B$ is safe because the same motion applies to all edits on both facets and all vertical sites. Every placement in the resulting frame is allowed, subject to the following necessary conditions.

Write $S$ for the $z$ vertical sites, $R=\partial S$, $t$ for links internal to $S$, and $h=|B\cap R|$. The degree in either list at a vertical site is at most two by star switching and minimal $z$. Set $L=B\triangle R$. Since $|L\triangle A|=13$, the number of exterior edits is

$$k=|A\setminus L|=n-1-3z+t+h,\qquad |L|=13+n-2k.$$

Each seeded degree is at least $4-n$ since $t\le z-1$ and the other sites contribute at most $2(z-1)$ to $h$. Enumerate positive sites directly. For one zero site require $t+\sum d_B(x)\ge1+3z-n$. For two zeros the bound in Pivot90.sites forces $n=6$, $k=0$, $t=z-1$. For $z=2$ the sites are adjacent. For $z=3$ the positive site has degree two and may be central or terminal in the path. Three zeros are impossible.

Choose $n-k$ interior edits, then $k$ exterior edits. The required prefix cancellation is bounded by the minimum over every subset of each [dense bank](../../phase89/pair11/limits.py). At maximal pair cancellation all pairs share squares and every prefix attains its pair bound. A remaining edit can increase a directional incidence by at most one except in its own direction, where it can add seven. The generator counts the first and second required edits along deficient axes. Every exterior edit needs positive horizontal loss since its crossing square has odd multiplicity. The average-loss and pair reserve tests are the [previous exterior procedure](../../phase89/prongs/). Full lists satisfy positive loss and the copying bound along every axis. Any incidence-13 axis requires flat length at least 17 and cannot have a smaller pair than the chosen one.

## Accelerated row and control

Only $(z,n)=(2,6)$ uses fast.py in the recorded primary search. A prior attempt stopped after 130 seconds without closing the row. For cancellations 8 and 9 the script computes the greatest possible minimum endpoint distance of two edges directly from the 18 and 3 canonical lists. This is invariant under all cube isometries. For edges at $x,y$ along $i,j$ the distance is the number of differing bits outside $\{i,j\}$. Reject pairs exceeding the computed bound. At an isolated vertical site with no seeded incident edit some interior edit must touch it, by positive loss. The search covers the case of two adjacent zero sites without this test.

| Vertical edits | Small size 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| 2 | 1,480 | 3,336 | 3,711 | 2,243 | 1,321 |
| 3 | 16 | 2 | 61 | 4 | 0 |

These 12,174 recorded words reduce to 10,560 representatives. The independent placement test tries 1,611 of 5,293,832 seed occurrences, restricted to at most one exterior edit. It compares sets of physical words and checks the physical syndrome keys of all recorded words and 535 sample outputs. It does not independently enumerate every seed or all larger exterior sets.

## Replaying the rejection

From this directory use Linux, Python 3.12 and GCC 13 on x86-64 with AVX2, POPCNT and BMI2.

~~~sh
python3 -B replay.py
python3 -B extra.py
~~~

The first command builds in empty scratch space and regenerates all banks, representative hashes, propagation runs and placement samples. The second verifies the empty cells, recomputes physical squares on [all representatives](charts.gz), and tries a much larger set of masks. It tests masks of five through seven deletions with at least $1+3r$ possible full squares for $r$ deletions and at least two private full squares per deletion. See [the density argument](../../phase85/zero/) and [the previous source bounds](../../phase89/). These tests allow 367,442 masks, including all 5,224 masks of the tighter worker. The scalar worker closes them in 537,904 nodes. The mask enumeration is independent. Both propagators use the same underlying field constraints. These native tests do not supply kernel terms of type Bound90.multi.
