# Two unbalanced seven-cube layers with freely chosen connectors

We generated a square-free 304-edge graph \(H\) of the seven-cube by vertex switches. Let \(K\) be any of the 131 nonoriginal 299-edge facets in the two supplied edit lists. Put \(H\) and \(K\) in opposite layers of an eight-cube, in any relative cube isometry. Both layers may lose arbitrary edges, and each of the 128 crossing positions is free.

| Restrictions on the final horizontal layers | Maximum size of the eight-cube graph | Witness |
|---|---:|---|
| Any horizontal deletions from the two parents | **678** | [304 + 299 horizontal edges and 75 connectors](603-horizontal.edges) |
| 300 + 298 edges, with seven horizontal counts 88,85,85,85,85,85,85 | **674** | [300 + 298 horizontal edges and 76 connectors](300-298.edges) |
| 301 + 297 edges, with the same seven horizontal counts | **674** | [301 + 297 horizontal edges and 76 connectors](301-297.edges) |
| 299 + 299, 302 + 296, 303 + 295 or 304 + 294, with the same seven horizontal counts | **674** | [Assignments of the five common deletions](redistributed.json) |

The 88-edge direction may be any horizontal direction. For the two unbalanced rows a graph of profile A would require 85 connectors. Both physical witnesses have horizontal counts (85,85,85,85,85,88,85). Their square-occupancy histograms, in order of occupancy 0 through 4, are respectively (1,308,39,1444,0) and (2,308,36,1446,0). The 678-edge witness has histogram (0,315,0,1477,0). Every edge and all 1,792 squares of each file were checked.

In the optimal trimmed placement, all five deleted edges belong to both parents. Each can be deleted in either of its two copies without changing the intersection, the horizontal spectrum, or the availability of the displayed 76 connectors. The 32 assignments realize all six possible distributions of the five deletions. The upper-bound proof uses the combined deletion counts and therefore applies to each distribution. A separate physical replay rebuilt all 32 edge sets, checked all 57,344 squares, and recorded the 32 hashes in 0.084 CPU seconds.

## Constructing and verifying the parents

The initial field selects the edge in direction \(i\) at \(x\) according to the parity of the bits below \(i\). Its two-dimensional square parity is always one. Switching a vertex toggles both incident edges of each square containing that vertex, preserving this property. The [fixed-seed search](spins.cpp) obtains \(H\) on zero-based restart 35. The [recorded bit string](scan.json) recovers every edge by XORing the initial bit and the two endpoint switch bits. The independent checker also enumerates its 672 squares. This construction does not require an external catalogue of extremal seven-cube graphs. No novelty of the seven-dimensional isometry type is claimed.

The 131 partners consist of all 45 nonempty edits of the 299-edge lower facet of [the input](source/one-square.edges) and all 86 nonempty edits of its upper facet. Both edit lists are supplied locally. Stage 57 checked that these layers are pairwise nonisometric and that 129 are outside its historical 11,115-class library. The bounds here only require the explicit 131 inputs. The independent replay inspects all 672 squares of every one. Earlier pool results treated pairs already in the library or one deletion from a 304-edge mother glued to a 295-edge library facet. Here the two parents lose up to five edges jointly for the target profiles, and most partners are outside that library. [The earlier identification of the 131 facets](../../phase57/layers/README.md) · [Comparison with the earlier pool](../../phase56/layers-a/README.md)

## Why matching answers the gluing question

For an aligned pair \(P,Q\), a crossing set is legal exactly when it is independent in the bipartite graph \(P\cap Q\) on the 128 positions. Its maximum size is \(128-\nu(P\cap Q)\), where \(\nu\) is maximum matching size. Deleting a single horizontal edge can reduce this matching size by at most one. Hence deleting horizontal edges never increases the best total size with free connectors.

The direct search visits \(131\cdot7!\cdot128=84{,}510{,}720\) alignments. The minimum untrimmed matching is 53. It follows that the best total size with arbitrary horizontal deletions is \(304+299+128-53=678\). The three values of the best untrimmed matching separately for each partner are 53 for 30 partners, 54 for 67, and 55 for 34.

For a chosen heavy direction, the vector of required deletion counts is the sum of the two parent spectra minus the seven desired counts. Its entries must be nonnegative and sum to five. There are 2,300,928 admissible alignments and 2,497,536 placements with a heavy direction marked. Any common edge that is removed may be assigned to either layer. Once the matching reaches a proposed threshold, remaining deletions can be filled within their required directions. The smallest parent direction contains more than five edges. The explicit witnesses also check each split directly.

For the upper bound, suppose a future legal set of deletions reduces the current matching below its present size. At least one edge of any displayed current maximum matching must be deleted. The enumeration branches only on these edges and decrements the corresponding directional allowance. An edge already deleted in one layer needs no second removal from the intersection. Counting a common edge only once and ignoring the populations of the two layers is a relaxation for upper bounds. If an untrimmed matching exceeds \(51+5=56\), five deletions cannot reduce it to 51. Only 865 alignments fell below 57, yielding 911 marked heavy-direction cases. All fail at 51. A matching of size 52 after five deletions is attained for each split, giving exactly \(598+128-52=674\). [Trimmed calculation and witness parameters](trim.json)

Two consequences describe how to leave these families.

- For any square-free 683-edge target and any simultaneous alignment with one of these parent pairs, **at least five horizontal target edges lie outside the parents**. Removing all such edges leaves a graph in the 678-edge family.
- Suppose the target has one of the two prescribed horizontal sizes and the prescribed horizontal spectrum, and each direction count within each target facet is no larger than the corresponding count of its own parent. Then a 683-edge target needs **at least nine horizontal edges outside the parents**. After removing \(k\) outside edges, restore the lost counts inside each direction of each parent. Horizontal squares remain absent. Each restored edge can complete at most one transverse square, which can be destroyed by removing a connector. The result belongs to the 674-edge family with at least \(683-k\) edges.

## Independent replay and scope

The independent [C++ checker](audit.cpp) moves the 304-edge parent and fixes each 299-edge partner, reversing the primary generator's choice. Two directional greedy matchings provide quick lower bounds. For unresolved placements it builds ordinary bipartite adjacency lists and finds augmenting paths with a separate algorithm. It reproduces all alignment and heavy-direction counts. In the 911 marked cases its deletion search partitions possibilities by the first removed matching edge and fixes earlier matching edges present. This uses 212,135 nodes. Each checker also reconstructs the input spectra. The [physical audit](audit.py) reads raw edge lists, verifies containment in the indicated parents after the indicated coordinate transformations, and counts every square. The 683-edge, one-square input is a negative control.

From this directory under Linux or WSL, the standalone independent replay is

~~~sh
python3 -B audit.py
~~~

To regenerate the independent 304-edge parent and the full primary classification, also run

~~~sh
python3 -B replay.py
python3 -B trim.py
python3 -B redistribute.py
~~~

All commands use only this directory, Python 3.10+, and an x86-64 C++20 compiler with POPCNT. The primary untrimmed scan took 4.244 CPU seconds, the targeted deletion search 1.812, and the original independent check 2.992. A second run of those three core commands from an isolated directory took **8.320 CPU seconds**, 12.203 wall seconds, and 122,632 KiB peak RSS. The receipt lists SHA-256 hashes of the 17 core input files. [Isolated replay](cold.json) · [Independent receipt](audit.json)

The calculation does not classify other 304-edge parents or unrestricted 300-, 301-, 297- and 298-edge facets. It supplies no 683-edge construction and leaves the general eight-cube question open.
