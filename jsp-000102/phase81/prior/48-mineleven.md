# The 53-defect, minimum-eleven, distance-fifteen catalogue

There are **5,618** cube-isometry classes of 53-coordinate-square syndromes with nearest odd repair of size 15 and minimum directional crossing count 11. A syndrome here is the set of squares on which the reference odd pattern changes to even. Every one of the 5,618 classes has a physical 15-edge representative and exact distance 15. These are candidates for a 683-edge graph. The geometric census concerns arbitrary edge sets before imposing square-freeness or cardinality 683. [All physical representatives in stable order](words.txt.gz) · [Independent metric and isometry receipt](audit.json)

The numbered input has one row per syndrome class, with ID equal to its zero-based line number. Each integer is $8x+i$ for an edge from $x$ to $x\mathbin{\mathtt{xor}}2^i$, with bit $i$ of $x$ clear. The SHA-256 of the uncompressed rows, including their final newline, is `c5f516d8e99e078558ef66554b77525791b1b96d6704ac8ca63daa4dcc099896`.

## Coverage

In a minimum crossing direction, split the 53 squares into two horizontal sets of sizes $a,b$ and eleven crossing squares. After interchanging shores take $a\le b$. Let $A,B$ be minimum physical corrections for the horizontal syndromes, of sizes $k,l$, and let $S$ be the set of vertical switches in a compatible representation. Its size is $s$. The 57 necessary parameter rows come from the stage-47 cut and perimeter bounds. This programme exhausts all 57, including the upper-shore sizes 12 and 13 in the $10+32$ split. [Parameter proof](../../phase47/geometry/README.md) · [Input table](../../phase47/geometry/table.json)

| $(a,b)$ | Lower sizes $k$ | Parameter rows | Classes before merging with other sections |
|---|---|---:|---:|
| $(18,24),(20,22)$ | $3$–$6$ and $4$–$6$, respectively | 21 | 4,540 |
| $(14,28),(16,26)$ | $3$ and $3$–$4$ | 15 | 2,523 |
| $(12,30)$ | $2$–$3$ | 11 | 5,429 |
| $(10,32)$ | $2$ | 10 | 1,762 |

The joins exclude the entire $(20,22,4),(18,24,3),(16,26,3),(12,30,2)$ parameter groups. The same physical syndrome may admit several minimum crossing axes and descriptions. After merging the four sections, 5,618 classes remain. [Central](central.json.gz) · [Middle](middle.json.gz) · [Lower](lower.json.gz) · [Sparse](sparse.json.gz)

For each permitted perimeter and size, enumerate the actual shore shapes $S$ up to cube isometry. Set $H=B\mathbin\triangle\delta S$. Then $|A\mathbin\triangle H|=11$ and a 15-minimal syndrome requires $|A|+|H|\ge15$. Thus $A$ and $H$ have at least two common edges. The first is sent to a marked standard edge and the second fixes a lookup into the rooted lower-shore catalogue. Trying both endpoints of the first edge and every axis permutation retains all relative placements. The two common edges with earliest index give a unique accepted designated pair for each rooted word. The eligible lower words are tested against the exact crossing cardinality and all eight direction counts. Strict shortening tests always provide a physical cut. The lower and upper minimum corrections are chosen separately, so only necessary conditions are used before testing the glued support. All output words in these four runs have exactly 15 entries. [Placement source](../thirteen/enumerate.py) · [Underlying cut and rooted alignment](../../phase47/geometry/inverse.cpp)

For upper-shore sizes 12 and 13 the seed generator still extends each admitted $Q_7$ correction by one physical edge, including an edge in a different component. At size $j$, use its pair cancellation count $c=\sum_F\lfloor |F\cap T|/2\rfloor$. A $j$-edge seed with count $c$ has a predecessor with count at least $\lceil c(j-2)/j\rceil$: on deleting each edge in turn the aggregate decrease on any square is at most twice that square's cancellation count. A concrete shortening on one, two or three vertices at a prefix persists for any superset. The seven-coordinate generator suppresses only isometric choices of new axes, canonicalizes completed prefixes, and applies these necessary rejections. The canonicalization uses dynamic edge vectors and full vertex labels. Its fixed-size seven-edge weight helper is never called by this generator. At the final exact count $c=(6l-32)/2$ the extended generator returns **56** labelled-orbit representatives at $l=12$ and **one** at $l=13$. The programme uses both. [Extended seed path and all section commands](group.py) · [Edge-growth source](../../phase39/slices/seven.cpp)

Across 690 shore boards, the programme found 1,076,379 contact joins, 77,324 of which satisfied all minimum crossings. It shortened 44,225, leaving 33,099 placements and 20,824 section/group-level canonical support outputs (the latter can repeat across groups). The physical-face canonicalization then yielded the stated 5,618 classes. Section receipts retain each board and each group's complete list of resulting signatures.

## Independent finite checks

A separate C++ programme enumerates all coordinate squares from their bottom vertices. For each published word it checks all 53 parity changes and counts crossings on all eight axes. Its isometry invariant tries each origin maximizing its histogram of distances to the marked squares. It distinguishes axes by the joint histogram of distance and whether that axis is free, equal to the origin, or opposite to the origin. It tests every permutation among equal axis histograms. Taking the least image gives a cube-isometry canonical form independently of the joining code. Across all words exactly 5,618 forms are distinct. A deliberately translated and permuted control has the same form as its original. [Independent code](audit.cpp)

A shortening cut for a 15-edge word has boundary below 30. By the edge-isoperimetric inequality for the cube, its smaller shore has at most four vertices. For example at sizes 5, 6 and 7 the minimum boundaries are 30, 34 and 38, and on sizes 8 through 128 the bound $s(8-\log_2 s)$ is at least 40. If a selected shore vertex touches no switch, removing it decreases cut-adjusted word length, since it has at most three neighbours in the shore. It suffices to enumerate all subsets of at most four switch endpoints. The independent programme checked 21,379,764 such subsets, proved every tabulated minimum is 15, and rejected a planted shorten-able 15-edge word. The audit reused the initial section files and independently reconstructed their metrics and distinctness. The initial geometric enumeration itself shares earlier project generators.

## Replay and resource limits

From this directory on Linux or WSL with Python 3 and a C++20 compiler, first run `python3 -B audit.py` to check all frozen records and the common physical file in approximately 1.65 CPU seconds. To rerun every placement, use the following commands.

~~~sh
python3 -B group.py central
python3 -B group.py middle
python3 -B group.py lower
python3 -B group.py sparse
python3 -B audit.py
~~~

The four geometry discovery runs consumed 22.257, 10.348, 21.718 and 21.161 CPU seconds respectively, including separate compilation. The largest measured join and its subsequent physical canonicalization took 12.351 wall seconds. The maximum child RSS was 230,260 KiB including compilation. Each seed and join subprocess had a 20-second limit and a 420 MiB address bound. Full coverage applies to minimum eleven within $D=53,t=15$. Other directional minima and other distances have separate parameter tables.

## Density results for all 5,618 classes

**3,408 classes cannot contain a square-free 683-edge graph.** The 2,210 remaining class IDs are listed together in the final ledger. On any fixed syndrome, a vertex-spin representation covers every physical edge graph with that syndrome. Let $Z$ count empty squares, $O$ count squares with just two opposite edges, and $Q$ be the sum of $(d-5)(d-6)/2$ over vertices. The wedge identity gives $3|E|=2048+Z-O-Q$ for square-free graphs, so the 683-edge target requires $Z-O-Q=1$. The reused integer factor programme values all 53 marked faces in the same physical spin coordinates, forbids full squares, and takes lower bounds on the degree charge from incident known edges. Local binary maximization gives an upper bound. If necessary a capped traversal charges further forced degree losses. A board is excluded only after attaining an upper bound below one or exhausting every compatible high-scoring branch. [Derivation of the objective and local charges](../../phase47/charge/README.md) · [Complete ID ledger](survivors.json.gz)

| Run | Classes checked | Newly excluded | Remaining after run | CPU seconds |
|---|---:|---:|---:|---:|
| Width 18, 30,000 nodes | 5,618 | 2,101 | 3,517 | 59.689 |
| Alternative neighbourhood choices at width 18, 100,000 nodes | 3,517 | 1,306 | 2,211 | 61.867 |
| Width 16 on ID 351, 60,000 nodes | 1 | 1 | 2,210 | 2.239 |

On ID 351 the width-16 decomposition gave maximum zero before the search. All 2,210 surviving boards reached the node cap in the second pass. No survivor is asserted to represent a 683-edge graph. The first two receipts include every reason for a cutoff and every integer upper-bound row. The final one-board check was identified by comparing the width-16 pilot to both full passes. [First pass](full18.json.gz) · [Second pass](rich18.json.gz) · [ID 351](board351.json.gz)

Use `python3 -B replay.py` for the short independent geometry and ledger checks. Use `python3 -B replay.py --geometry --density` to rebuild all joins, geometry and the three final price runs using the stage-47/48 programme sources. The short replay reads archived price rows and verifies the ID accounting and termination conditions. Recomputing the price rows uses the same algorithm as discovery. The final uncompressed survivor ledger has SHA-256 `46c9c799c737f160e6a03a8e244ddb239fab443478dab8224f6967fbfe0073c6`.

