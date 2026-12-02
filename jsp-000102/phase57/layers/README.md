# Simultaneous changes to the two facets of the one-square A graph

A square-free Q8 graph with edge counts (88,85,85,85,85,85,85,85) would have 598 horizontal edges across each 85-edge cut. **For each of these seven cuts, at least one of its Q7 facets would have to add at least nine edges to every independently positioned copy of either starting facet.** The starting facets are the two 299-edge slices of the specified 683-edge graph with one square. All deletions and every choice of the 128 connecting edges are allowed by this necessary condition. The seven cuts supply at least seven distinct facets with this property. No unrestricted decision for 683 follows.

Among the combined **11,244 seven-dimensional classes** of this stage and stage 56, all A-compatible 598-edge pairings together admit only one representative placement and connector choice with exactly one full square. Up to simultaneous cube isometry this is the original 683-edge graph. Its only full square visits 37, 39, 167 and 165; its occupancy histogram is (0,295,6,1490,1). Thus D, which counts even-occupancy squares including the full square, is 7. This family cannot realize an A one-square example with D at least 53. The 683-edge file here is a negative control for the unrestricted square-free question. [Exact edge list](one-square.edges) · [Verified counts](complete.json)

## All local modifications up to eight additions per facet

We treat the two input facets separately first. Each contains 299 physical edges of Q7. Select an arbitrary set of at most eight of its 149 missing edges. Its original edges may be removed anywhere. The table counts all graphs retaining 299 or more edges after such a modification. Every qualifying graph has exactly 299. Each row counts labelled physical edge sets in the original coordinates.

| New edges in one facet | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | Total | Outside the stage-56 pool up to isometry |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower | 1 | 0 | 0 | 0 | 0 | 0 | 18 | 0 | 27 | 46 | 45 |
| Upper | 1 | 0 | 0 | 2 | 0 | 0 | 18 | 1 | 65 | 87 | 84 |

The two archived tables contain all additions and deletions. Each edge has code eight times its lower seven-bit vertex plus its direction. [Lower facet edits](facet-0.json) · [Upper facet edits](facet-1.json)

To see that the enumeration covers a putative solution H, put its additions in increasing edge order. Start with the unmodified facet. When its next addition completes a square, one of the three other edges must be absent from H. The previous additions are all present in H; therefore at least one such edge belongs to the original facet and is deleted in H. The six squares incident with a given Q7 edge have disjoint sets of other boundary edges. Branch on one original edge per newly completed square. This keeps the temporary deletion set inside the true deletion set and never deletes an addition. Each intermediate graph is square-free. Extra deletions of H can be deferred. If H has at least 299 edges, its total deletions cannot exceed its additions. Hence no branch representing it needs more than eight deletions.

For the pruning test, count the original three-edge squares of each unchosen missing edge that the current deletions have not hit. Each requires a different future deletion before that edge can be present in a final square-free graph. Adding other edges cannot remove a requirement. With d deletions used, a future eligible edge must therefore have count at most 8−d. If a additions have been chosen and fewer than d−a eligible edges remain after the current index, restoring 299 edges is impossible. The implementation applies this necessary condition before recursing. Every stored terminal with at least 299 edges has equal numbers of additions and deletions. Since the branch's final deletion set lies inside the actual one, a qualifying completion cannot include further deletions at such a terminal. This proves that all qualifying *physical* graphs have been listed, including trades spanning disjoint regions. The two complete searches visited 113,990,701 and 122,113,631 nodes, below their fixed caps. [C++ search](local.cpp)

With the original relative coordinates fixed, both facets may change independently. To reach 598 horizontal edges each must retain 299, so all 46 × 87 pairs are tested. Their optimized total sizes are 676 (1,283 pairs), 677 (1,514), 678 (751), 679 (329), 680 (117), 681 (3) and 682 (5). Exactly 54 pairs have the A horizontal spectrum; of these one reaches 682. A separate search taking additions jointly in both facets, with six in total, checked 5,723,991 nodes and agrees at that radius. Its direct larger trial was stopped after 35,000,001 visits; the separate-facet enumeration above certifies the eight-per-facet theorem. [Joint-radius-six audit](joint-small.json) · [Driver](joint_small.py)

## Independent coordinate changes and the single-square question

All 133 physical Q7 graphs have different isometry types. Of them 129 are new to the 11,115-class stage-56 pool. The stage-56 pool contains 2,659 classes with exactly 299 edges. Since a new layer has 299 edges, any partner giving the target total 598 must have 299 as well. We therefore compare every pair from the 2,788-class 299-edge pool, with every relative signed coordinate permutation that gives the horizontal spectrum (88,85,85,85,85,85,85). Equal-size layer pairs can be ordered using their IDs because all relative maps and their inverses are visited. Counts below refer to unquotiented signed permutations for the chosen representatives. Different placements need not be inequivalent.

| Number of newly introduced facets | Pair/heavy-axis choices | Qualifying relative placements | Minimum common matching | Maximum square-free Q8 edges |
|---:|---:|---:|---:|---:|
| 0 | 62,179 | 222,025,216 | 44 | 682 |
| 1 | 25,214 | 133,307,648 | 45 | 681 |
| 2 | 1,343 | 6,187,008 | 46 | 680 |

There are 361,519,872 measured placements in this table. With the earlier stage-56 counts for non-299 pairs this gives 655,139,840 placements for the whole enlarged catalogue. The other horizontal weight splits previously had optimal total at most 677 and do not contain a newly introduced layer.

Let C be the intersection of the two horizontal graphs on their common 128 vertex positions. A connector set I of size 85 has exactly as many full squares as edges induced by I in C. A square-free connector set is independent, so its maximum size is 128−ν(C). If exactly one edge e of C is induced, deleting e leaves an independent set of size 85. Therefore ν(C−e) ≤ 43 and ν(C) ≤ 44. Conversely a 43-vertex cover of C−e supplies 85 connectors; in the case ν(C)=44 these connectors necessarily contain both endpoints of e. This characterization allows direct enumeration of all one-square examples, including connector choices which were not optimal for the original C.

Only one representative placement has ν(C)=44. Of its 192 common edges, only (37,39) can lower the matching number to 43. The independent checker removes each of the 192 edges and computes a matching and equal-sized cover anew. For the exceptional edge, a 43-vertex cover is unique. Indeed if any of its 43 vertices v is omitted, all its neighbors must enter the alternative cover. Removing those neighbors leaves another bipartite cover problem; its optimum plus the forced number of neighbors is respectively 45, 46, 47 or 48 for 3, 19, 20 and 1 of the vertices. The resulting connector choice gives the archived edge list byte for byte. [Critical placement](critical.json) · [Cover enumeration](critical.py) · [Independent numerical audit](audit.json)

The independent scan takes a moving graph and inverse axis map first, queries a table of ordered resident spectra, builds the translated banks recursively, and constructs explicit matchings greedily in two orders. Only one placement in the entire table fails to display 45 independent edges after both greedy orders; the alternating-path routine on that placement returns 44. For the 133 local facets, a separate direct test groups by degree and neighbor-degree statistics, then enumerates rooted coordinate bijections whenever the invariant ties. It confirms their pairwise inequivalence and comparison with the 2,659 old classes. Both scans use the earlier canonically ordered words to identify the same labels. The exhaustive radius-eight edit generator is shared; every stored edit is separately verified on all 672 Q7 squares. A positive control removes a known horizontal edge, then the local enumerator successfully restores it above the modified baseline. A planted horizontal square makes the same enumerator reject the input. [Independent scanner](critical_scan.cpp) · [Physical verifier](audit.py)

## Replay and cost

### Offline replay from the public files

On x86-64 Linux or WSL with Python 3.10+ and G++20, run the following from this directory.

~~~sh
python3 -B standalone.py
~~~

Only eight local files are needed: `standalone.py`, `standalone.json`, `critical.py`, `critical_scan.cpp`, `local.cpp`, `one-square.edges`, `facet-0.json` and `facet-1.json`. No external data or solver is used. The program regenerates all 46 and 87 facet edits from the two 299-edge slices, checks every generated graph on its 672 squares, proves the 133 isometry types distinct, and tests all 6,807,552 compatible relative placements of pairs from these 133 facets. One placement has matching size 44, in the original relative orientation; its unique 85-position one-square lift has the square through 37, 39, 167, 165. All other placements have an explicit matching of size at least 45. This smaller computation alone proves the nine-additions necessity above for **each** of the seven 85-edge cuts. The published physical graph is simultaneously a positive control for a single-square example and a negative control for square-freeness. The reference local replay used 14.00 CPU seconds, 15.76 wall seconds and 132,684 KiB peak RSS.

### Checking the larger historical library

The counts for the 11,244-class union, the 129 classes outside the historical pool, and comparisons with non-299 layers additionally require the 11,115-class stage-56 library or its pinned inputs. Its 894-parent cache and 8,254 precomputed facet representatives derive in part from third-party data. The combined cache has no confirmed public redistribution grant and is omitted from the self-contained public subset. If you hold the prior local research bundle, one command checks its SHA-256, unpacks it into a fresh directory, and reruns both full stage-57 scanners there:

~~~sh
python3 -B standalone.py --upstream-zip /path/to/q8-phase56-native-local.zip
~~~

Use the exact 3,591,127-byte stage-56 research bundle with SHA-256 `37e1dfb3dfd1c2e869d55a13567d65d3bcb2ddc279fae0eb7d58ae3077eeaf0c`. The replay reconstructs the 11,115 classes using the stage-52 representatives, the stage-51 seedbook and stage-54 edit list. It checks the previous non-299 aggregate against the archived stage-56 receipt; the separate stage-56 package driver can regenerate that receipt. Both full stage-57 scans have been re-run using only this archive and the present directory. Without the historical bundle, the eight-file replay above remains unconditional and complete within the stated local neighborhood.

In this directory use x86-64 Linux or WSL, Python 3.10+ and G++ with C++20 and POPCNT:

~~~sh
python3 -B replay.py
python3 -B audit.py
python3 -B joint_small.py
~~~

The first two runs use the phase-56 A graph, the stage-51 seedbook, the stage-52 Q7 representatives, the stage-54 edit list, and the stage-56 layer library and receipts. They also import the inherited seven-dimensional matching code, stage-53 physical matching code and the project's independent graph verifier. Each run compiles in a fresh directory. The complete and independent runtime and peak RSS are recorded in complete.json and audit.json. A supplementary PySAT script tries 2,500-conflict solver probes by addition count; it returned solver-UNSAT for one and two additions in each facet and UNKNOWN for three through eight. These exploratory calls do not certify the exhaustive theorem. [Small solver probe](sat_check.py)

The cutoff leaves open candidates whose relevant facet needs nine or more additional edges, and layouts using further Q7 classes or horizontal graphs with their own full square. No new square-free 683-edge graph was found.
