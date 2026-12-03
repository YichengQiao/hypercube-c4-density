# Translations of the heavy holes

Suppose a square-free graph in the eight-cube has profile $(88,85^7)$. The 40 missing edges in the heavy direction form a set $H$ of sites in the seven-cube. Write $b_v=|H\triangle(H+v)|/2$ for a nonzero translation $v$, identifying axes with their unit vectors. Each $b_v$ is even, since $40-b_v$ counts both ends of each hole pair.

1. For any distinct ordinary axes $j,k$ and any two distinct $v,w$ in $\{j,k,j+k\}$, we have $2b_v+b_w\ge44$. At most one of those three symmetric differences is below 32. In particular at least six unit differences are at least 32. If one unit difference is 12, the other six and the six diagonals involving that unit direction are at least 64.
2. Over the seven axes, $\sum_j b_j\ge134$. Equivalently, **at most 73 edges** of the seven-cube join two heavy holes.

The proof is elementary. It uses no numerical cube extremal result. The existence of a graph with this profile and sharpness of the second bound remain open here.

## Cells

Fix two ordinary axes $j,k$. Their 32 four-site cells correspond to three-cubes upon restoring the heavy direction. Each contains at most six light edges (two square-free layers), and at most four if the cell has no hole (each pair of copies contributes at most one). Since the total is 170, the number $N$ of cells with holes satisfies $N\ge21$.

There are $S_v=(40+b_v)/2$ pairs in direction $v$ containing holes, so exactly $S_v-N$ cells have holes in both $v$-pairs. A pair in the distinct direction $w$ with both sites in $H$ must be in one of these cells. Thus $(40-b_w)/2\le2(S_v-N)$. This gives the first bound. Two even numbers below 16 give a weighted sum at most 42. The Lean module also checks a local linear form of this argument.

## Counting fully missing cells

Write $F_{jk}$ for the number of cells with all four sites in $H$. Using $v=j,w=k$, the bound above improves to
$$(40-b_k)/2\le S_j-N+F_{jk},\qquad b_k\ge42-b_j-2F_{jk}.$$
Indeed only a full cell can contain two $k$-pairs of holes. Equality in the second inequality implies $N=21$, and there is no cell whose holes are exactly two diagonally opposite sites (that cell would contribute one to $S_j-N$ and zero hole pairs along $k$).

Choose $j$ minimizing $b_j=b$. In the six-cube obtained by forgetting $j$, let $U_j$ consist of the $(40-b)/2$ sites where both originals are holes. Then $F_{jk}$ counts the induced $k$ edges of $U_j$. Hence
$$\sum_i b_i\ge b+\sum_{k\ne j}\max\{b,44-2b,42-b-2F_{jk}\}.$$

We give the small counting details to avoid relying on a catalogue. Moving singleton fibers of a set along one axis to the zero end preserves its edge count in that direction and cannot decrease any other directional count. Indeed the overlap of two parallel fibers then equals the smaller size. Iterate until the sum of vertex weights stops decreasing, obtaining a downset. Its total induced edge count equals the sum of the weights of its vertices. An active axis is one whose singleton belongs to the downset.

* For $b\le10$, use $b+6(44-2b)\ge154$. For $b\ge20$, use $7b\ge140$.
* For $b=12,14$ the induced edge counts of sets of size 14 and 13 are at most 25 and 22 respectively. The displayed bound gives at least 142 and 138. These small bounds follow, for example, by taking $E(0)=E(1)=0$ and $E(n)=\max_{1\le a\le n/2}[E(a)+E(n-a)+a]$. Split along a nonconstant coordinate to verify this upper bound. For $n=2,\ldots,14$ the values are $1,2,4,5,7,9,12,13,15,17,20,22,25$.
* For $b=16$, $U_j$ has size 12. We claim $\sum_{k\ne j}\min(F_{jk},5)\le19$, giving $16+6\cdot26-38=134$. Compress first. With at most three active axes the bound is immediate. With four, the set is a four-cube with four vertices removed. In each axis its edge count is four plus the edge count among the removed vertices in that axis. The four removed vertices have affine span of dimension at most three over the binary field, so they cannot supply all four unit directions. With five or six active axes, at most six sites have rank at least two, including at most one triple (two triples entail at least five pairs). Rank four entails 16 sites. Thus the total rank is at most 18.
* For $b=18$, $U_j$ has size 11. After compression, if at most five axes are active then $\sum_{k\ne j}\min(F_{jk},3)\le15$. With six active axes, only four higher ranks remain. If all are pairs the total rank is 14, and if a triple occurs it comes with its three pairs, giving directional counts $4,4,4,1,1,1$. Thus the truncated sum is still at most 15, and equality needs precisely five active axes. With five active axes and a triple, the only remaining pair cannot raise both axes outside the triple to count three. Without a triple the rank sum is 15. Consequently equality forces directional counts $3,3,3,3,3,0$ both before and after compression.

The last case gives $18+6\cdot24-30=132$. It remains to rule out equality.

## Why 132 is impossible

Equality forces six axes with $b_j=18$ and a seventh axis $d$ with $b_d=24$. Each of the six minimizes $b_j$, so each $U_j$ has three edges in each of the other five axes and none along $d$.

Each $U_j$ is connected. Otherwise a partition into two nonadjacent sets of sizes $a$ and $11-a$, with $2\le a\le5$, gives at most 14 edges by the table above. The only other possibility is an isolated vertex and a set of ten sites with 15 edges in at least five axes. After compression at least five axes would be active, leaving at most four higher ranks and at most one triple. The rank sum is then at most 14.

Thus $U_j$ lies in one half cut by $d$. Since $F_{jk}=3$ for all pairs among the six, these halves agree. In the other half there are no neighboring holes. For each pair $j,k$ among the six we have $b_k=42-b_j-2F_{jk}$. Hence diagonal-only hole pairs in a cell are impossible, and $N=21$. The holes in the other half therefore have mutual distance at least three. Append a parity bit to obtain length seven and distance at least four. For $m$ points the sum of all pair distances is at least $4\binom m2$ and at most $7m^2/4$ by counting disagreements in each position, so $m\le8$.

In that half each of the six directions carries at most $32+8=40$ edges across the two heavy layers. Accordingly the common half must carry at least $6(85-40)=270$ edges in its two six-cubes. Yet for every $j,k$ among the six, $N=21$ makes the cell bounds exact, since $21\cdot6+11\cdot4=170$. Each of the two horizontal squares in each cell is nonempty, as their combined size is at least four and each size is at most three.

In a six-cube with $e$ edges and every square nonempty and incomplete, the number of incident edge pairs is at least $8e-640$, by $\binom t2\ge4t-10$ at each vertex. Such a pair determines a unique square. A square with $s$ edges contributes at most $s-1$ pairs. Thus the total is at most $5e-240$. This gives $e\le133$ and the two six-cubes have at most 266 edges, a contradiction. Evenness now gives 134.

## Reproduction and scope

    lean -j1 Pair77.lean
    python -B check.py
    python -B compress.py

The Lean 4.19.0 kernel checks the first bound for any list of 32 legal column-count cells with the two stated totals, and the parity implication. The printed axioms are propext and Quot.sound. Construction of these cells from the cube and the second bound are paper proofs. The first script verifies the local inequality on all square-free labeled three-cubes and gives a family attaining the pair inequality in the independent-cell relaxation. The second enumerates downsets of size 10 to 14, by adding vertices in increasing integer order once all immediate predecessors are present. It checks the numerical bounds before the exclusion of equality. Neither family asserts existence of a 683-edge graph. Timings and counts are in the three JSON files.
