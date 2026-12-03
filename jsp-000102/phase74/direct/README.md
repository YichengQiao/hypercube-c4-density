# Independent checks at 247 ordinary edges

Let the heavy edge count in a light-axis facet of profile A be 51. Assume the ordinary six columns in this facet total 247 and one of them, $j$, has 37 edges. Consider only the case where cutting along $j$ gives 6 and 7 missing heavy sites. The two five-column counts sum to 210. By the inherited [prism capacities](../../phase69/quarter/README.md) they are $(104,106)$ or $(103,107)$. The first branch has the complete independent verification below. For the second branch this directory checks the lower atlas and one of the two far computations. The other computations are in [near129](../near129/) and [far](../far/).

## Independent direct count at 104 + 106

Take the complete [130 census](../../phase73/atlas/) and [131 atlas](../../phase64/census/atlas131.json.gz). There are 421 and 482 representatives respectively with the required marked counts 26 and 25, in each case uniquely positioned. [run.py](run.py) and [all.cpp](all.cpp) fix the small prism and try all positions of the large prism, reversing the normalization of the [first computation](../equality/README.md). No projected charts, quota restrictions, choice of minimum axis or unaugmentability conditions enter this step. Each isometry used to normalize the low prism acts on both prisms. The marked axis is mapped to 5. The residual isometries permute the other five axes and allow all 64 translations.

A legal set of 37 joins is independent in the two prisms' common graph. Group small prisms by holes and ordered column counts. The [near tree](../../phase73/odd58/README.md) tests matchings at common edges, splitting a group into both children if necessary. A matching larger than 27 obstructs all group members. At matching number 27 its unmatched sites belong to every possible join set. One can iterate on the residual graph after deleting these sites and their neighbors. Every retained member is checked for compatibility and reduced by its low prism stabilizer. There are 1,551,974,400 placements and 2,182,069 successes before quotienting, giving 2,070,136 pair representatives. Of these, 214 have matching number 26, the rest 27. All have trivial paired stabilizer. The two enumerations agree on each quota and matching number. [export.py](export.py) checks the necessary sites separately for every tight member by alternating reachability.

[transport.py](transport.py) visits all exact join sets by independent set branching, using the matching bound and compulsory sites at equality. It finds 2,303,883 choices. For each non-cutting ordinary edge addable inside the larger prism, the homologous edge in the other prism and both joins must be present. Otherwise the edge can be added to the near facet. Delete its homologous far edge if present, or any far edge in that direction if absent. This preserves the global direction counts and prevents a square across the original cut. The resulting near total 248 with 37 at $j$ is excluded by the [preceding phase](../../phase73/README.md). This argument is about the hypothetical whole graph.

The result is 141,216 pairs with 178,114 exact choices. The [comparison](compare.h) matches each exact graph to the first computation, removing its full canonical word from a set. It refines invariant vertex labels and tries every tied choice of base vertex and tied ordinary-axis permutation. Equality is tested on the two complete prism words and join mask. Hash ties in the refinement cannot change this equivalence. No graph remains unmatched or repeated.

### Far placements

The far ordinary sheets must have 132 and 131 edges in either order. [bank.py](bank.py) uses the complete atlas and forms every ordered quota split by subtraction from 85. For each representative, all ordered counts of its spectrum have equal orbit mass by coordinate permutation. The [alternative phase-73 engine](../../phase73/odd58/alternate.py) checks those masses. It varies both sheets freely, with the [three matching test](../../phase73/odd58/README.md) and optional translated matching orders. The 51 near marked sites and 37 far marked edges give the same packing budget 70.

The 90,082 exact graphs in spectrum $(37,41,41,42,43,43)$ give 22,822 partial boards by common-edge grouping after aligning the quotas and hole set. [last.h](last.h) checks by direct bit inclusion that each exact graph contains one retained partial graph with the same holes and quotas. Other exact choices remain separate. A packing found on any subgraph with unchanged marked sites persists for all larger edge sets. The totals sum over boards.

| Domain | Boards | Ordinary cost at most 43 | Far cost also at most 27 | Survive packing |
|---|---:|---:|---:|---:|
| 104+106 after transfer | 110,854 | 51,511,949 | 1,040,790 | 0 |
| 104+106 with three even counts, before transfer | 9,997 | 914,592 | 8,722 | 0 |
| 103+107 with three even counts, supplied joins | 31,673 | 1,607,410 | 12,999 | 0 |

The second line covers 17,543 prism pair classes and overlaps the first. The third uses the other group's near enumeration as input. The main [far audit](left.py) and these two [ancillary audits](far.py) are native computations. No claim of a Lean reflection of these rows is made.

## Independent complete 129-edge marked atlas

[marked.py](marked.py) audits the [near129 atlas](../near129/atlas.gz) using only physical square constraints and the 129,26 counts. It does not require a prior five-cube census.

Fix the marked direction. The six missing addresses form a subset of the 32 vertices of a five-cube. Its 80 edges are slots with multiplicity 0, 1 or 2 across the two sheets. A slot not touching a missing site has capacity one. At each horizontal square the four multiplicities sum to at most six. Start with all capacities. At an overfull square branch on the first slot still needing a decrement, locking preceding slots. If no square is overfull, choose the remaining decrements in nondecreasing slot order until the mass is 103. For every legal word the first excessive slot is unique at each branch. This gives every word once.

Color the single slots by sheet. At a square without empty slots, the single slots must include both colors. This is necessary and sufficient to avoid a horizontal square. [trit.cpp](trit.cpp) contracts two-literal inequalities with signed identifications, propagates fixed colors and branches on unfixed ones. Unconstrained variables each have two choices. The counts include both sheet orders.

All 906,192 six-site masks fall into 472 orbits. The 94,731 candidate words yield 838,052 colorings on the normalized masks, concentrated on seven orbits. Weighting by mask orbit size gives 504,184,320 labelled graphs for the prescribed axis. [marked.cpp](marked.cpp) separately checks every graph for the 129-edge count, unique marked count 26, all 240 squares, distinct full isometry classes and correct stabilizer size. The orbit masses of all 65,729 representatives, divided by six to fix the axis, match the direct count separately on every mask orbit. Thus the list is complete.

## Independent completeness of the other four marked lists

[othermarks.py](othermarks.py) substitutes the number of holes and total horizontal weight in the same exhaustive integer algorithm. For seven holes all 3,365,856 masks form 1,326 orbits. For each input it verifies uniqueness of the distinguished axis on each representative and compares all mask-orbit masses separately. These computations establish completeness of the **marked subsets** of the input atlases without assuming any upstream classification of dense graphs. No conclusion about graphs with none of the specified column counts follows from this comparison.

| Total | Marked count | Ordinary total | Representatives | Labelled graphs for one fixed axis | CPU seconds |
|---:|---:|---:|---:|---:|---:|
| 129 | 26 | 103 | 65,729 | 504,184,320 | 8.56 |
| 130 | 26 | 104 | 421 | 3,079,680 | 7.03 |
| 130 | 25 | 105 | 40,756 | 312,879,104 | 11.66 |
| 131 | 25 | 106 | 482 | 3,686,400 | 9.02 |
| 132 | 25 | 107 | 4 | 30,720 | 9.21 |

Use `python3 -B replay.py --marks` for all five lists. The four additional receipts are [130/26](mark130.json), [130/25](mark130h.json), [131/25](mark131.json) and [132/25](mark132.json). The larger computation for the remaining 128/26 case, subject to ordinary quotas, is in [marked128](../marked128/).

## Replay

Use Linux or WSL, Python 3.11+, G++ with C++20 and BMI2. Default replay reads the other ledgers and repeats the full 129 atlas check. Geometry replay also recomputes the paired graph and transfer checks. Full replay adds all far computations. Supply an existing exact-join or three-even stream with the optional flags shown by the command's help to avoid regenerating that upstream file. Its SHA-256 must agree with the original receipt.

~~~sh
python3 -B replay.py
python3 -B replay.py --geometry
nvcc -std=c++17 -ptx -arch=compute_86 check.cu -o check.ptx
nvcc -std=c++17 -ptx -arch=compute_86 -DSTRIDE=12039744 check.cu -o wide.ptx
python3 -B replay.py --full --ptx "$PWD"
~~~

Adjust compiler architecture and include directory for the host. Without PTX the slower CPU-only option may require increasing the timeout. On the local WSL host the marked atlas check took 8.56 CPU seconds, direct reverse census 34.42 with the binary already built, necessary-site export 4.44 and exact-graph comparison 14.47. The two ancillary GPU-assisted scans used 4.73 and 19.66 host CPU seconds. The principal six quota groups were run in two invocations. The first was stopped after saving four finished groups to introduce the grouping optimization for the fifth. The combined measured cost was 465.85 host CPU seconds, 484.63 elapsed seconds and 805,484 KiB maximum host RSS. GPU memory was not measured. These are component timings. The full driver in one invocation and the CPU-only far computations are unmeasured.
