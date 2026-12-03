# Exactly 52 edges in a specified direction of Q7

**The maximum is 300 edges** when a specified direction contains exactly 52. At most 248 edges can be selected in the other six directions combined. h12-300.edges attains equality with direction counts 40, 42, 42, 40, 42, 42, 52. Its 672 squares consist of 108 one-edge and 564 three-edge squares.

For profile A in Q8, take a light-axis cut with 12 near-side holes in the heavy direction. Across the two shores the six ordinary columns require 510 edges. The other shore has two Q6 sheets of at most 132 each. Therefore the only remaining horizontal pairs, ordered near first, are (246,264), (247,263), (248,262). No existence result for these three pairings is claimed.

## Why the finite reduction covers every graph

Removal of ordinary edges preserves all 52 specified-direction edges and square-freeness, so it suffices to exclude exactly 249 ordinary edges. Write H for the twelve missing addresses in Q6, and choose a least of the six ordinary directions for the last bit. The other five must contain at least 208 edges. Split H along that last bit, with k holes below and 12−k above, k≤6 after swapping halves.

Each half is a pair of Q5 sheets. For t holes its horizontal edge count is at most 80+5t by double slots and at most 100+t by ex(Q6,C4)=132. For k≤3 the sum is at most (80+5k)+(112−k)≤204. For k=4,5,6 the maximum pairs are respectively 100+108, 101+107, 104+104. The five-hole bound of 101 uses the independently archived physical prism refinements in phase68/cuts/refined.json and its four-face prices. The six-hole bound of 104 uses the Q6 census: a six-cube with 26 edges in a direction cannot have 131 or 132 edges. See phase68/joint/unrestricted.json and phase64/censuscheck for its scope and underlying census. Thus the other five directions contain precisely 208 ordinary edges, and the selected direction has 41. No direction can hold more than 32+12=44 edges since two selected horizontal copies at a slot need a hole at an endpoint. Only three unordered spectra are possible:

| Six ordinary direction counts | Joined masks passing all projections | Records with the actual direction assignment |
|---|---:|---:|
| 41,41,41,41,41,44 | 0 | 0 |
| 41,41,41,41,42,43 | 0 | 0 |
| 41,41,41,42,42,42 | 11 | 38 |

## Labelled cuts and physical formulas

For any exact hole mask M on a j-cube, T_j(M) is the largest number of horizontal edges in two j-cube sheets whose vertical holes are M. Both front ends read the verified phase63/transfer/caps.txt for j=1,2,3,4. In a five-cube half, the sum of T4 across all ten constituent four-faces counts each horizontal edge four times. This removes every five-dimensional mask unable to reach its half's quota. Componentwise thresholds use the upper bounds stated above. A simultaneous isometry of the first five axes puts the smaller half in canonical position. The second half runs over all surviving labelled masks. At k=6 either half may be normalized; no assumption distinguishes them.

| k | Qualifying labelled lower masks | Lower representatives | Labelled upper masks | Joined placements |
|---:|---:|---:|---:|---:|
| 4 | 120 | 1 | 29,380 | 29,380 |
| 5 | 7,680 | 7 | 800 | 5,600 |
| 6 | 7,920 | 11 | 7,920 | 87,120 |

For each placement and each allowed order of the first five direction counts, all nonempty ordinary-axis sets I of size ≤4 obey the necessary bound that the sum of their columns is at most the sum of the parallel T_|I| costs. This leaves the 38 labelled records. The primary enumerator specializes phase68/joint/boards.cpp. The independent C++ enumerator generates subsets recursively, lists all 120 coordinate permutations and 32 translations for each needed orbit, constructs physical masks for all slices, and checks every retained direction order on each slice family. The two enumerations agree on all 38 raw physical records, including labels.

The primary terminal uses the six-dimensional isometry group to reduce the 38 rows to three, with multiplicities 12, 14, 12. terminal.py reconstructs the earlier six-sheet SAT encoding and checks all three certificates. The second terminal **handles all 38 rows separately** using 384 edge-major horizontal variables, independently defined slots and a unary threshold tree. Both vertical-edge prohibitions and both horizontal copies of every Q6 square are present. Each permitted vertical slot has two physical edge copies; each slot whose two vertical edges are present permits at most one. A missing slot contributes its unit loss, and each absent copy at a two-copy slot contributes one. Bounds on these losses are precisely lower bounds on the six column totals after projecting the auxiliary variables. If necessary the columns can be trimmed independently. The 38 separately generated raw proofs are accepted by the C drat-trim checker. Their compressed archive is 69,278 bytes.

## Reproduction

For the complete independent upper bound and the physical equality graph, use the following commands from this directory on Linux/WSL with Python 3, gcc and a BMI2-capable g++ C++20 host. No Python SAT package is needed for this route.

    python3 -B cut_audit.py
    python3 -B labelled.py
    python3 -B witness.py

The older inputs are phase63/transfer/caps.txt and the C source proof/q6_recheck/drat-trim.c at the cube8-c4 project root. The C scalar bounds and local capacity table are inherited from the cited census and prism computations. The three commands recheck their application, all physical terminals and the equality graph; they do not reprove those earlier census theorems.

    python3 -B slices.py --count
    python3 -B slices.py
    python3 -B terminal.py

This second route additionally requires phase68/joint/boards.cpp, phase68/h11sat/solve.py, and python-sat for generating the primary CNFs. The three archived terminal certificates and all 38 unmerged certificates have already been checked independently of their producing solvers. Searches used CaDiCaL 1.9.5 through python-sat. witness.py --export reconstructs the explicit equality case from the locked earlier twelve-hole spin search in phase68/construction/search.json.

| Run | Recorded local CPU seconds | Wall seconds |
|---|---:|---:|
| Class-size estimate including compilation | 1.001 | 1.686 |
| First complete projection including compilation | 0.982 | 1.746 |
| Three physical formulas, solve and DRAT check | 0.731 | 1.650 |
| Independent front end including compilation | 0.862 | 2.061 |
| All 38 unmerged formulas, solve and DRAT check | 2.068 | 3.114 |

The largest recorded single-child peak was 218,948 KiB. full.json.gz records the actual cut inputs, closed.json the three reduced formulas, and labelled.json all individual formula and proof digests. h12-300.json records the equality graph's byte digest.

