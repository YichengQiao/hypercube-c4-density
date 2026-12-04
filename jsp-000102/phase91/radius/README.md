# Distance to odd square occupancy at 59 even squares

For an edge set in the eight-cube let $D$ count coordinate squares with even occupancy and let $\tau$ be the fewest edge toggles that make every square odd.

* If $D=59$ then $\tau\le21$. A square-free graph with 439 edges attains 21.
* If $D=59$ and every direction occurs in at least 11 even squares, then $\tau\le17$.
* If $D=59$ and the graph is square-free with at least 683 edges, then $\tau\le17$. This applies to all direction profiles.

Here square-free means free of full coordinate squares, equivalently free of four-cycles. The last statement removes the large-distance cases. It uses no global threshold on $D$ or $\tau$, no direction counts, and no upper bound for the extremal number. The separately established distance floor of 15 at 683 edges leaves 15 and 17. Both remain beyond the scope of this calculation.

## Coverage

The inputs and the proof of the [phase 82 slicing method](../../phase82/radius/README.md) apply with $59$ in place of $55$. The vertical direction is chosen with the fewest even squares $v$. Each horizontal seven-cube has an even number of such squares since each edge there belongs to six squares. Thus $v$ is odd, and $v\le13$ since the eight incidences sum to $118$. Let $a,b$ be the two horizontal defect counts, $P$ the $v$ vertical defects projected to seven-cube edges, and $A,B$ shortest horizontal words of sizes $k,l$. The word $A\triangle B\triangle P$ has even sum on every square by three-cube parity. It therefore equals a vertex cut $\partial S$. Choose the smaller side of the cut and minimize its size $s$ across all pairs of shortest horizontal words. Write $R=|\partial S|$.

Combining the layers with vertical edits on $S$, absorbing the cut into either layer, and copying either layer supply the bounds
$$
\tau\le\min\{k+l+s,\ k+l+R-2|A\cap\partial S|,\ k+l+R-2|B\cap\partial S|,\ 2\min(k,l)+v\}.
$$
Also $|k-l|\le v$, $|a-b|\le6v$ and $\tau$ is odd. The incidence and cut-intersection tests in [rows91.py](rows91.py) give 363, 105, 17, 2, 0 necessary rows at thresholds 19, 21, 23, 25, 27, respectively. The seed censuses recheck the absence of shortest seven-cube words of lengths 11 and 12 at weights 28 and 30, respectively. Seed generation and its reverse collision thresholds are as in phase 82.

Two reductions leave 358 rows at threshold 19, grouped into 70 jobs.

1. At $(v,a,b,k,l)=(13,14,32,3,16)$, the copied word $A\triangle P$ has length at most 16 and is therefore shortest on the second layer. The empty shore suffices, subsuming all four nonempty-shore rows.
2. A nonempty subset $U$ of $S$ must strictly increase each horizontal length when its cut is toggled. A tie would replace $S$ by the smaller $S\setminus U$. Consequently two adjacent degree-three sites of the same horizontal word with their joining edge absent cannot both be in $S$. Otherwise their two-site cut has 12 edges and six hits. This also eliminates the sole row $(7,18,34,6,9,4)$ with $R=20$ or 22. Indeed $|A\triangle\partial S|\le9+7$ implies at least five cut hits by $A$. Its regenerated unique seed is two adjacent three-star centers using the same three transverse directions, with joining edge absent. If neither center belongs to $S$, at most four edges hit the cut. If exactly one belongs, two leaves of the opposite star must belong as well. These three sites are pairwise nonadjacent. Since $S$ induces at least three edges, its fourth site must be a common neighbor of the three. The only such neighbor is the opposite center, which is forbidden. This argument avoids generating the $(34,9)$ bank.

The largest remaining shore has seven sites and perimeter 31, hence nine internal edges. Across any varying coordinate, splits $1+6$ and $2+5$ permit at most eight edges. The remaining split $3+4$ must attain $2+4+3=9$. Its four-site side is a square, and all three sites on the other side project into that square. Thus the shore is a three-cube minus one site. Six-site shores have perimeter 28 or 30 and use the [phase 82 construction](../../phase82/mid/README.md). The independent check [cards.py](cards.py) recovers the internal-edge upper bounds in dimensions zero through eight recursively using at most $\min(u,w)$ crossing edges for parts of sizes $u,w$.

The implementation may interchange the two layers. For $v=1$, [single.cpp](single.cpp) tries all 448 slots of $P$ and takes $A,A\triangle P$ with empty shore. Otherwise put $H=B\triangle\partial S$. The ordinary inverse procedure fixes $B$, places $S$ and then places $A$ using at least three edges common to $A,H$, since $2|A\cap H|=k+|H|-v\ge19-v$. If $2k+v=19$, then $|H|=19-k$ and $A\subseteq H$. Selected jobs directly try every such subset. For some shores of size at most four [direct.inc](direct.inc) enumerates all sets of the specified size and perimeter once, ordering sites by decreasing $B$-degree. The sum of the largest available degrees bounds further cut hits from above. Each internal selected edge subtracts two hits. Explicit cuts yielding length at most 17 remove a case. Longer output lengths are upper bounds on the minimum.

| Least incidence | Charts of length 19 | Charts of length 21 | Classes represented by 19 | Additional classes represented by 21 |
|---:|---:|---:|---:|---:|
| 1 | 1,239 | 167 | 770 | 55 |
| 3 | 17,246 | 624 | 10,927 | 164 |
| 5 | 32,716 | 15 | 21,520 | 0 |
| 7 | 13,325 | 0 | 7,591 | 0 |
| 9 | 1,461 | 0 | 764 | 0 |
| 11, 13 | 0 | 0 | 0 | 0 |

All 66,793 charts are grouped by the entire sorted list of 59 transformed squares under cube isometries. The independent incidence-column check validates every chart and every retained word against the physical 1,792 squares. It does not regenerate the placements.

## Score and exceptions

For a square-free graph of size $e$ the wedge count gives
$$Z-O-\sum_x q(d_x)=3e-2048,\qquad q(d)=(d-5)(d-6)/2,$$
where $Z,O$ count empty and opposite-pair squares. At least 683 edges require a score of at least one. Every graph on a fixed defect set is the prefix-parity reference toggled by the listed word and a cut. The algorithm maximizes a relaxation over the vertex bits of the cut. Each even square contributes $1,-1,0,-60$ for empty, opposite, adjacent and full respectively. The full penalty dominates all possible positive rewards. Odd squares need no term. For each site charge the minimum over completions of a subset of its spokes. The optional [grow.inc](grow.inc) enlarges these subsets subject to a table-size budget, preserving the validity of each local charge.

The [phase 86 solver](../../phase86/seven/README.md) eliminates spins and then charges nonnegative conditional losses and any additional degree costs as more bits are assigned. Partial scores cannot exceed 59 since each original positive term contributes at most one and is used once. Clipping a negative sum at −128 or a loss at 127 can only relax the bounds. The 41,789 recorded successful plans finish below their individual caps without a positive leaf, visiting 1,220,833,740 nodes. The 187 scalar controls cover every successful setting, including the last one. They share the factor definitions and use wider integers and a separate elimination implementation.

The two exceptional indices in the zero-based list have direct physical proofs. In 361 all 19 edits have direction 5. In 362 there are 16 such edits and three disjoint direction-4 slots, with codes 364, 372, 380. Dropping the direction-5 toggles still repairs every square in both horizontal shores.

More generally, suppose a repair to two odd shores only removes edges of a matching and keeps the crossing edges. For a removed slot, each of the six transverse horizontal directions has at most one selected arm at its two ends after repair. Otherwise oddness forces the parallel edge and the original square was full. Hence the two repaired total degrees sum to at most $7+t$, where $t$ indicates that both crossing edges are present. Since $q(d)+2d\ge9$, the two charges plus $2t$ total at least four. Summing over the matching gives $Q+2W\ge4r$ for $r$ removals and the waste $W$ of phase 76. Its budget inequality gives $24e+7Q+Q'+12W\le16384+24r$. Thus $24e\le16384$, so $e\le682$. For at most three horizontal edits forming a matching, the prior three-deletion theorem forces pure removals if $e\ge683$.

## Sharpness and verification scope

[sharp.json](sharp.json) specifies a square-free example by vertex bits of the prefix-parity reference followed by 21 deletions. Its square occupancies from zero to four are $(21,1101,38,632,0)$. For a set of $s\le128$ sites the number of edited cut edges is at most 21 and at most the sum of the $s$ highest edit degrees. The eight largest are $(3,3,3,3,2,2,2,2)$. These upper bounds never exceed half the minimum perimeter at size $s$, so no cut shortens this repair.

Lean 4.19.0 verifies the general matching argument in **Matching91.cost**, **Matching91.upper** and **Matching91.three**, and the two physical defect sets in **Rows91.smallMatching** and **Rows91.lastTwo**. The Boolean parameter of the latter selects 361 or 362. **Shore91.strict** and **Shore91.five** check the cut-count arithmetic under the stated size and optimality hypotheses. All print only standard axioms. The exhaustive slice enumeration, seed geometry, isometry grouping, sharpness example and other 41,789 decisions remain native computations. No theorem here verifies those programs in Lean.

## Reproduction

Use Linux or WSL, Python 3.10+ and GCC C++20 on x86-64 with AVX2, BMI2 and POPCNT. Keep the phase 82, 85 and 86 source trees in place. Run in this directory with assertions enabled and CUBE48_EMIT_PLAN unset.

~~~sh
python3 -B cards.py
python3 -B sharp.py
python3 -B replay.py full
~~~

The full command starts in a new temporary directory and compares the regenerated geometry and every successful plan, then runs the scalar sample. Modes **check**, **prices**, **scalar** take the geometry as input. **check** verifies integrity and index coverage only. [cost.json](cost.json) records the plaintext SHA-256 digests and discovery rounds as configuration, number entering, number remaining and process-plus-child CPU seconds. Discovery pricing took 264.18 CPU seconds including unsuccessful settings. [cold.json](cold.json) gives the fresh successful-plan measurements. No GPU or SAT solver is used.

The clean WSL replay took 626.66 CPU seconds and 632.74 elapsed seconds, with 805,172 KiB maximum RSS as measured by GNU time. The driver attributes 425.08 CPU seconds to geometry, 167.29 to successful plans and 33.71 to scalar controls. The incidence and witness checks ran separately.

With the project's compiled dependencies on LEAN_PATH, add the directory used for the new object files to LEAN_PATH and run

~~~sh
lean Shore91.lean
lean -o Matching91.olean Matching91.lean
lean Rows91.lean
~~~

The imports are Flat89, Sharp76 and Ledger80 together with Matching91. The full native replay and Lean builds are separate commands.
