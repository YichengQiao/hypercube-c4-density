# Nine crossing defects and one preferred vertical edit

Let a square-free 683-edge subgraph of the eight-cube have 55 even squares, minimum crossing count nine and distance 15 to the fully odd labellings. Choose **any** axis of minimum crossing count. Among closest repairs minimize the number of edits parallel to this axis. This number cannot equal one. Combined with [the larger vertical counts](../v9/README.md), it must be zero. No direction profile is imposed. This argument leaves the zero-vertical case to a separate computation.

## Geometric coverage

Use the [same notation, seed generation, copying inequalities and degree limits](../v9/README.md). For one vertical edit its site $x$ has a seven-edge radial star $R$. The opposite horizontal edit sets $A,B$ have sizes $n\le m$, with $n+m=14$. The strict copying bound gives $4\le n\le7$. Horizontal defect counts belong to $16,18,\ldots,30$ and sum to 46. Root on $B$, taking the smaller defect count in case of equal size. Write $L=B\triangle R$. From $|A\triangle L|=9$ and $d_B(x)\le2$ we obtain
\[
 k=|A\setminus L|=n+d_B(x)-6\le3,\qquad |L|=9+n-2k .
\]
Select all possible $n-k$ entries of $L$. Every additional edit outside $L$ has an odd edit count on its crossing square, so its [positive loss](../../phase83/pair/README.md) must come from horizontal squares.

Suppose $s$ exterior edits remain and they must gain cancellation $D$ on the horizontal squares. Summing their final losses over squares gives at most $2D$. If their individual effects from inserting each *alone* into the current prefix are $h_e$, then
\[
 s\le2D,\qquad D\le\sum_e h_e+\binom{s}{2}.
\]
Indeed each new pair can occur in at most one square. [One84.localBounds](One84.lean) verifies the two inequalities on each square and [One84.someFirst](One84.lean) sums them with explicit incidence, pair-count and positive-loss premises. Thus some next edge satisfies $s h_e+\binom{s}{2}\ge D$. The search [tries every such edge](extra.cpp) regardless of its order and excludes those already placed. Consequently the raw counts may repeat unordered sets. The final edge is chosen by exact remaining cancellation. Connectivity is never assumed.

For $n=6,d_B(x)=0$, $k=0$. Some radial edit must be selected for the vertical edit to have positive loss. There are at most two. If none of the neighbours of $x$ meets $B$, these radial edits have no horizontal square in common with any edge of $B$. One radial edit leaves five edges contributing at most seven cancellations. Two leave four edges contributing at most six, plus one radial cancellation. Therefore in this case a required cancellation of eight or more is impossible. [geo.py](geo.py) checks the five-edge bound by exhaustive seed generation at each higher possible cancellation, 8 through 10. It also checks the empty six-edge seed catalogue at defect weight 16.

## Computation

| Smaller side | Seed placements at a vertical site | Passing direction, copy and loss tests | Literal entries |
|---:|---:|---:|---:|
| 4 | 19,164 | 251,235 | 182,566 |
| 5 | 611,988 | 660,923 | 396,768 |
| 6 | 766,981 | 1,369,432 | 412,676 |
| 7 | 4,549 | 2,321,256 | 198,985 |

[The independent physical key](audit.py) checks every one of the 1,190,995 literal entries against the 802,667 terminal entries, which cover 787,146 distinct square-syndrome orbits. [Radial selection](radial.py) independently rebuilds the full four-edit-side group, sampling up to 128 and two seeds per weight respectively in the five- and six-edit groups. Of its 444,163 outcomes, 442,023 match and 2,140 have explicit cuts. For the seven-edit side, [direct unordered triple enumeration](brute.cpp) covers 166,906,032 extensions of 12 fixed prefixes and checks physical incidence after a pair-interaction count. Of the 919 accepted, 909 match a terminal and ten have explicit cuts. These samples do not certify independent generation for all the five-, six- and seven-edit groups.

The role filter and density propagation are [inherited](../v7/README.md). A vertex in no pinned spin constraint has all eight spokes undetermined. With no edits and unused degree-charge budget $j\le7$ common to source, target and union, its possible degrees are the integers with $(d-5)(d-6)/2\le j$. [acc.py](acc.py) calculates this interval directly. [lookup.py](lookup.py) compares the original worker to this version on 784 words and 68,415 roles. The results and node counts are identical.

Across all 802,667 terminal entries, the five density runs considered 69,567,279 deletion masks and visited 230,706,119 search nodes. Every block ended with zero unresolved masks at depth limit 24. The five runs took 812.21 CPU seconds. All recorded stage times sum to 1,042.88 CPU seconds with cached seeds available. This sum excludes preliminary trials (including an unoptimized six-edit-side trial stopped after 130 wall seconds), Lean compilation and repeat checks. After optimizing the six-edit-side generator, we reran the other three groups against their recorded hashes.

## Verification

Run `python3 -B replay.py` under Linux or WSL with Python 3.10+, GCC C++20 and x86-64 AVX2. This rebuilds all inputs in temporary storage. Use `python3 -B replay.py --summary` only to check the archived block coverage and tails.

With Arms83 and Core75 available, run `lean -j1 One84.lean` in Lean 4.19.0. `One84.pack` checks the cardinality reduction. `One84.someFirst` checks the exterior selection rule with the indicated counting premises. The physical enumeration, transfer of isometries and density exclusion are native and paper results outside Lean.
