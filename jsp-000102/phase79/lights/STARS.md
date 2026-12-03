# Three light cuts cost at least 31

Every square-free graph with direction counts $(88,85^7)$ has horizontal distance sum at least **31 on each triple of light axes** and at least **75 over the seven light axes**. There is no even-face count cutoff in this result. It does not settle whether any such graph exists.

Use the reductions and inherited premises in [NEXT](NEXT.md) and [FOUR](FOUR.md). Zero distance and zero pivots are incompatible with the mixed parities on the other axes, and the five-site case was excluded. Thus for a tied light triple it suffices to eliminate the three four-site cores described in FOUR. We use the multiple-repair pricing idea of the parallel investigation in phase80/roles. Our implementation constructs the physical faces directly and intersects the deletion patterns across all minimum-size gauges, independently of that group's two-gauge candidate generator. This note and its programs can be read and run without phase80.

Let $F$ be the four colored sites, $B$ the 12 prescribed edits touching $F$, and $G$ the target. The 3 edits not touching $F$ are all along distinguished axes. Write $t$ for the number of deletions among the three. Switching any subset of $F$ in the odd source changes $B$ to $W$ by toggling the edges of its cut. The 3 outer edits and their roles stay fixed. If $M$ records the edges absent in $G$ among all 28 edges touching $F$, the new source $H$ has
$$r=t+|W\cap M|,\qquad |H|=680+2r-|W|.$$
Necessarily $r\ge5$ by the obstruction to covering every empty target square with four physical edges. Also $|H|\le682$ by the odd-source degree identity. When $|W|=12$, this gives $r\le7$. For other gauges we do not impose this latter bound.

Let $U=G\cup H$. Write $N$ for its full-square count, $O$ for its two-opposite-edge count, and $q(d)=(d-5)(d-6)/2$. Then
$$N-O=1+3r+\sum_x q(d_U(x)).$$
Indeed the wedge count is $7|U|-1792+N-O$ by nonemptiness of all squares, and also $10|U|-3840+\sum_x q(d_U(x))$. The same calculation in $H$ gives total charge $2048-3|H|$. Its two parity shores have equal charge since each degree sum counts all edges and each odd square has equally many wedges on the two shores. All charges are nonnegative.

There are 85 physical squares meeting $F$. The central square is fully specified by $M,W$. On each of 24 lateral squares the fourth edge is parallel to a common square axis, hence is unchanged. Its status follows by source oddness. We reject a nonodd central source square and any fully selected target square in these 25 tests. We compute $N-O$ on them exactly. Each of the remaining 60 squares meets $F$ once and contains two spokes. A full union square must contain a deletion and an odd number of additions. Without an outer edit its two spokes must thus be switched with opposite roles. Each distinguished exterior edge belongs to at most one of these 60 squares. The program checks this for all physical possibilities. Allowing three more full squares covers all outer edits. Squares missing $F$ entirely cost at most $t(3-t)$ further full squares, since two edges from opposite roles are needed and specify at most one square.

For each gauge with $|W|=12$, first enumerate $W\cap M$. Count all core-touching squares with a core deletion and an odd number of core additions. Adding $3+t(3-t)$ gives an upper bound on $N$, which must reach $1+3r$. Intersect these finite tables on the physical target bits shared by the gauges. Enumerate all still-unspecified bits on the 28 positions. On each resulting assignment the site degrees in $F$ are known exactly. For every gauge check both source charge budgets and the upper bound on $N-O$ against $1+3r+\sum_{x\in F}q(d_U(x))$. There is no branching over outside edge positions or restriction on the behavior of the rest of the graph.

The joined tables give 138,817 assignments. Four pass the final tests in the base gauge alone. None passes in all 16 gauges. The resulting light-axis sum follows by sorting the seven costs, since the third must be at least 11.

    python3 -B replay.py
    python3 -B stars.py
    lean -j1 Lights79.lean

Use Linux or WSL with Python 3.10+, g++ supporting C++20, and Lean 4.19.0. The stars replay including compilation took 0.806 CPU seconds and peaked at 137,980 KiB. The native counting stage alone took about 0.02 CPU seconds. [stars.json](stars.json) records all 12 rows. The default five-site replay uses the prior even-face bound. The optional no-cutoff pass in NEXT removes that dependency. Lean checks the final sum implication as Lights79.light75. Its premise and the other physical counting statements are proved on paper with native enumeration. The [Lean receipt](lean.json) lists the actual axioms and costs.
