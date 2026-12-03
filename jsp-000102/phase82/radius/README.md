# The repair radius at 55 even squares

Write $D$ for the number of even-occupancy coordinate squares of an edge set of the eight-cube. Write $\tau$ for its minimum Hamming distance to an edge set with odd occupancy on every square.

**Native finite result.** For $D=55$, every edge set has $\tau\le19$. If it has at least 683 edges and no full square, then $\tau\le17$. No directional counts or bounds on empty squares enter this result. For 683 edges, the project's separate previous lower bound $\tau\ge15$ therefore leaves 15 and 17. This computation does not settle either of those distances.

## Replay

From the files in release.txt, run `python3 -B replay.py` under Linux or WSL with Python 3.10+, GCC C++20 and x86 POPCNT. Leave CUBE48_EMIT_PLAN unset. The driver creates a temporary directory, compiles three programs, regenerates the split lists and physical representatives, and checks every final price against checks.json. No other project files, SAT solver, network or GPU are needed. One complete run used 18.255 CPU seconds, 20.825 elapsed seconds and 230,336 KiB peak child RSS. The routine is a native computation with a mathematical coverage argument. No Lean or independent proof-system verification is claimed here.

## Slice coverage

Work over the two-element field. The signing of direction $i$ by the parity of the coordinates preceding $i$ is odd on every square. A repair word has odd intersection precisely with the $D$ even squares of the graph. All words for the same square set differ by vertex cuts, since a zero-square-sum labeling integrates to vertex potentials along paths (swap adjacent directions and cancel repeated steps). Counting incidences modulo two gives $\tau\equiv D\bmod2$.

Choose a direction of minimum incidence $v$ in the defective squares. The horizontal counts $a\le b$ satisfy $a+b+v=55$. Both are even since every seven-cube edge belongs to six squares. Thus $v$ is odd and $v\le 110/8$. Write $P$ for the $v$ crossing squares projected to edges of the seven-cube. Let $A,B$ be minimum horizontal repair words of sizes $k,l$. Every three-cube contains an even number of defects. Applied to prisms this shows that $A\triangle B\triangle P$ is a cut $\partial S$, with the smaller shore of size $s\le64$. Set $R=|\partial S|$. Three global words combine the two horizontal words with vertical sites $S$, or absorb the entire cut into either horizontal word. Their sizes are
$$
k+l+s,\qquad k+l+R-2|A\cap\partial S|,\qquad k+l+R-2|B\cap\partial S|.
$$
Copying one layer and toggling $P$ on the other gives another bound $2\min(k,l)+v$. It also proves $|k-l|\le v$ and $b-a\le6v$.

`bounds.py` uses the same copying and vertical-shore bounds recursively, starting with breadth-first enumeration in dimension four. The perimeter at size $s$ is at least $ns-2\sum_{r<s}\mathrm{popcount}(r)$ by cube edge isoperimetry. For these finite dimensions the internal-edge upper bound can equally be checked recursively by splitting into parts of sizes $u,w$ and allowing at most $\min(u,w)$ edges between them. The axis counts must sum to twice the defect count. If no axis has nonzero defect counts on both horizontal sides, every defect contains one common vertex (choose the nonempty side whenever possible). Its direction pairs have even parity on all triangles by three-cube parity, so form a cut of the complete graph with at most $\lfloor n^2/4\rfloor$ pairs. Also any single defect requires another defect on each of its $n-2$ incident three-cubes, with distinct witnesses. These tests give radius at most 21 at $(8,55)$ and at most 11 and 12 for $(7,28)$ and $(7,30)$ respectively.

For a seven-cube word of size $k$ with $a$ defects the collision count $\sum_F\lfloor |F\cap A|/2\rfloor$ is $(6k-a)/2\le\binom{k}{2}$. Under deletion of one edge the sum of the possible losses over all $k$ choices is at most twice the collision count, by counting on each square. This gives the reverse thresholds in `seed.cpp`. Every subset of a minimum word is minimum for its own defects, so explicit improving cuts on a single vertex, adjacent pair or three-vertex path may always reject that subset. New coordinates on which all old vertices are zero may be permuted freely. The two largest seed searches at 28 and 30 defects are empty, lowering the preceding bounds by one each.

Assume $\tau\ge19$. `rows.py` requires each displayed size to be at least 19. It tests the possible intersections of $A,B$ inside and outside the cut using $|A\triangle B\triangle\partial S|=v$. Each word hits the cut at most $\lfloor R/2\rfloor$ times by minimality and at most $3s$ times by singleton cuts. There are 77 parameter rows. `geometry.py` generates shore representatives by translating a site to zero and sorting the seven coordinate columns, trying all orderings of the sites.

`inverse.cpp` fixes $B$ and tries all placements of the shore under translations and coordinate permutations. To achieve the required cut hits some shore site must have $B$-degree at least the required hits divided by $s$. The least such site anchors the placement. Put $H=B\triangle\partial S$. For fixed $A,H$ the entire defect set is determined, with crossing projection $A\triangle H$. Thus one representation per isometry class of $H$ suffices when subsequently trying all placements of $A$. Before placing $A$, a cut that shortens the incomplete word to at most $17-k$ discards it safely by the triangle inequality.

Since $k+|H|\ge19$, the overlap $|A\cap H|=(k+|H|-v)/2\ge3$. The first three common edges anchor the relative placement. The first edge goes to the origin along axis zero, including either orientation, and all free permutations are considered. The remaining tests check the minimum axis count and look for explicit improving cuts. Unsuccessful shortening searches preserve the word. `classes.py` groups by the *actual* square set after cube isometries. The sole retained 21-edge word has the same square set up to isometry as a 19-edge word. The resulting upper covering list has 9, 61 and 39 entries at $v=1,3,5$ respectively and none elsewhere. Minimality of each listed word is unnecessary.

## Physical edge bound

Write $F,Z,O$ for counts of full, empty and opposite-pair-only squares. Put $q(d)=(d-5)(d-6)/2\ge0$ for integer degrees. Counting incident pairs of selected edges on squares gives
$$
F+Z-O=3|G|-2048+\sum_x q(d_x).
$$
Thus a square-free graph with at least 683 edges needs $Z-O-\sum q\ge1$.

For each representative, every graph with these defects is the reference signing XOR the representative XOR two endpoint spins at each edge. A cyclic axis permutation in checks.json preserves the problem. Only the 55 even squares can contribute. `worker.cpp` gives them scores $1,-1,0,-500$ for empty, opposite-only, adjacent-only and full. On square-free graphs this is exact. The spins at corners of these squares are called active. For $r$ selected edges among $h$ priced incident slots, a valid degree charge is $\min_{r\le d\le r+8-h}q(d)$. For $h<4$ this minimum vanishes.

The first step prices subsets of active spokes and eliminates the spins by exact maximization, storing for each eliminated bit the nonnegative difference from its conditional maximum. These differences telescope to the loss from the computed maximum for any assignment. The second step prices all active neighbors at each vertex, minimizing over the center bit as well when the center is inactive. Only the excess above the first charge is added. For each such excess table, successive prefix minima give nonnegative increments. The search starts with the maximum minus 1 and the initial minima, and charges the exact losses and increments as bits become available. All new variable orders preserve the conditioning dependencies. The first spin can be fixed to zero by simultaneous complementation.

`checks.json` lists a width limit, plan style, ordering option and cyclic shift, then the coarse maximum, actual width, extra-table count, initial charge, visited nodes, maximum depth, leaves and completion flag. All 109 searches finished strictly below their per-row cap of 220 million nodes, with zero leaves and 152,349,565 nodes in total. A cap hit or failed compilation would fail replay.

The slice code adapts project phases 34 and 47 and their earlier geometric routines. The price code adapts the phase 48 charge and seventeen routines. The release carries the required source snapshots. The CPU figure is for the selected successful configurations only.
