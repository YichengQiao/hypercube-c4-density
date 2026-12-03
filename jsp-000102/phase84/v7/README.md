# Seven crossing defects and a preferred vertical edit

Suppose a square-free 683-edge eight-cube graph has 55 even-occupancy squares, minimum crossing count seven, and distance 15 from the fully odd labelings. **For each minimizing axis there is a closest repair using no edits parallel to it.** This conclusion uses no direction-profile assumption. It leaves the zero-vertical case and other distances to separate arguments.

## Which repairs are tested?

Minimize the number $z$ of vertical edits among all closest repairs for a fixed minimum axis. Suppose $z>0$. Let $S$ be their sites, $R=\partial S$ the projected cut, and $t=|E(S)|$. Let the horizontal edit sets be $A,B$ in increasing size order $n,m$. The [copying bound](../../phase81/Copy81.lean) gives horizontal minima at least four, and the [strict version](../../phase81/Shore81.lean) gives at least five if $z>0$. Hence $z\le5$. All horizontal degrees are at most four by eight-cube star switching. Each degree at a site of $S$ is at most two, since a larger degree permits shortening or tying with fewer vertical edits. If $n=5$, it is shortest for its own facet and has maximum degree three. Degrees four at both copies of one address outside $S$ shorten by the two-vertex vertical cut.

The crossing set is $A\triangle B\triangle R$ with size seven. Thus $7z-2t=|R|\le22-z$. Four sites have at most four internal links and five at most six by bipartiteness, so $z\le3$. Write $b=|B\cap R|$, $L=B\triangle R$. Direct counting gives
\[
 k=|A\setminus L|=n-4-3z+t+b\le n-5,
 \qquad |L|=7+n-2k .
\]
Here $b\le2z$ and $t+1\le z$. Every site in $S$ must have $B$ degree at least $7-n$, since all other sites together pay at most $2(z-1)$ of $b$. The reversed inequality implies $m+t\ge4+z$. These slot bounds are proved in [Arms84.pack](Arms84.lean) with explicit cardinality, incidence and internal-link premises.

Horizontal defect counts are even and sum to 48. Neither is below 18 by the [earlier seven-cube bound](../../phase81/five/README.md), since each facet's own minimum is between five and nine. For equal-sized words root on the smaller defect count. The seed catalogue [upper.cpp](../../phase81/axis/upper.cpp) allows degree four. The [join](join.cpp) chooses all permitted sites and $n-k$ entries of $L$, then $k\le2$ edges outside. It checks the exact horizontal cancellation, all directional minima and copying bounds, and [positive loss](../../phase83/pair/README.md). When $k>0$ the last exterior edge cannot get positive loss from its crossing square, which is odd in the edit word. It must cancel at least one previously odd horizontal square. No connectivity of the exterior edges is required.

## Counts and independent checks

| $z$ | $n$ | Direction, copy and loss pass | After explicit cuts | Literal outputs |
|---:|---:|---:|---:|---:|
| 3 | 5 | 2,070 | 2,070 | 738 |
| 3 | 6 | 7,735 | 7,735 | 692 |
| 2 | 5 | 15,009 | 14,964 | 8,768 |
| 2 | 6 | 51,683 | 51,569 | 23,807 |
| 1 | 5 | 210,611 | 210,331 | 152,200 |
| 1 | 6 | 616,231 | 614,866 | 332,879 |
| 1 | 7 | 684,956 | 682,229 | 182,589 |

Cuts of at most four vertices can shorten a word or tie with a new zero-loss edit. The latter invokes positive loss for **every** closest repair. Quotients compare complete transformed square lists. Retesting all deletion roles on a representative allows the repair and the target to change by isometry, and allows any other labelling with that square syndrome.

For $z\ge2$ [independent.py](independent.py) reconstructs all 76,497 pre-cut candidates independently from radial and tangential edge choices, with the same seeds. Every candidate either matches the terminal list (76,338) or is rejected by an explicit cut (159). The 31,855 terminal entries represent 31,192 orbits. For $z=1$ the independent program checks all 667,668 normalized literal rows against the 513,138 terminal entries (506,141 orbits). [sample.py](sample.py) also independently reconstructs **all** $n=5$ placements, and a stratified sample with at most 120 seeds per weight for $n=6$ and two for $n=7$. Of its 537,463 words, 535,028 match and 2,435 have explicit cut witnesses. This does not constitute a second exhaustive generation for $z=1,n>5$.

The [inherited role filter](../../phase83/nested/low.cpp) charges disjoint pairs of addition endpoints. If there are at most $u$ possible source blockers, their degree sum is at most $7+u$. The combined source charge is at least 4, 2 or 1 for $u=0,1,2$ respectively. When $u=0$ and neither endpoint has another addition, the union costs at least one further unit by the degree-sum bound. [Physical propagation](../../phase80/connected/README.md) is as in the preceding phases. For $z=1$, [acc.py](acc.py) tabulates the same eight-way square test and omits redundant pins of known bits. No role survives. Truncation without contradiction counts as survival.

Depth 24 suffices for all 3,106,436 roles with $z\ge2$ (13,148,211 nodes) and 48,159,008 roles with $z=1$ (151,540,913 nodes). [lookup.py](lookup.py) compares the original and tabulated workers on 502 words with 47,281 roles. They return identical results including the node counts. The JSON timings sum to 1,020.54 CPU seconds including 69.66 seconds in preliminary pilots. This sum excludes compilation of the independent driver in its first run and separate Lean checks.

## Reproduction

Run `python3 -B replay.py` with Linux or WSL, Python 3.10+, GCC C++20 and x86-64 AVX2. It creates temporary files, regenerates the seven geometry cases, checks all individual density block hashes and reruns the independent checks. `python3 -B replay.py --summary` only checks archived block coverage, empty tails and pilot counts. In the individual receipts, CPU includes subprocesses measured during the indicated steps. Shared seed caches affect their timing.

Compile `lean -j1 Arms84.lean` with Arms83 and Core75 available under Lean 4.19.0. The arithmetic uses the usual three axioms. The catalogue, physical placement, role propagation and complete exclusion are outside Lean.
