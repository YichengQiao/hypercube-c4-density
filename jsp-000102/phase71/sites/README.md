# Physical exclusions at 42 joins

The theorem **Matches71.noPhysical** excludes every row of the [448-record list](../j42/sites.json.gz). It quantifies over the unknown $AB,DB,DC$ joins and all ordinary edges of $D$. No matching bound or forced join is assumed in this theorem. The data specify the ordinary edges in $A,B,C$, their two $AC$ join words, and the heavy holes in $B,C,D$. Only the square constraints needed for the contradiction are imposed.

## Assumptions

A room has two ordinary five-cube sheets and one heavy coordinate. Write $D$ for the room shared by the 12-hole and 13-hole sides and $A$ for the opposite room. The 12-hole side is $DB$. The local theorem uses the bounds

* At least 262 ordinary edges in $AB$. This follows from the [13-hole upper bound](../column/) and the six ordinary direction counts of 85 in the full graph.
* At least 42 joins in $DB$ and at least 85 in $AB$ and $DC$ together.
* At least 85 horizontal edges in each of the other five directions, counted across all four rooms.

The statement is conditional on membership of the marked geometric list. The enumeration mapping the relevant $Q_8$ cases to that list, the 13-hole bound, and the transport from a globally labelled graph to the local chart are outside these two Lean modules.

## Proof and representation

In each sheet the selected $AB$ sites cannot contain both endpoints of a horizontal edge selected in both rooms. The exporter proposes matchings in this common graph and marks sites avoided by some matching of the indicated size. Lean checks all 8,915 proposed matchings directly. Every edge is physical and common to both rooms, and the matched endpoints followed by the unmatched sites permute the 32 vertices. If the number of $AB$ joins plus the matching size reaches 32, every unmatched site is selected. The 262 ordinary edges force equality on both sheets by a checked arithmetic identity for each row. Each marked site has a checked avoiding witness. No assertion of matching optimality from Python is used.

At each base vertex, the four $DB,DC$ join bits satisfy two heavy-square restrictions and two squares of room corners. The latter use the selected $AC$ sites and the proved $AB$ sites. Their joint capacity is at most the minimum of two bounds. The first sums the two heavy-square capacities. The second subtracts from four the number of sheets on which both $AB$ and $AC$ are forced. The aggregate falls strictly short of the required $63+m_0+m_1$ joins in 440 rows, where $m_j$ is the matching size in sheet $j$.

In the other eight rows every site must attain its cap. An ordinary direction of $D$ requires 20 edges from its 16 slots and four holes. The slot bound of one plus the number of incident holes must therefore also be attained throughout that direction. At an exhibited slot, all choices at its two saturated sites conflict with at least one of the four squares along $DB$ or $DC$ when the ordinary slot is saturated. Lean checks both endpoint domains and both sheet bits at that slot.

A horizontal column is a 16-bit word. Slot $t$ in direction $d$ has lower vertex obtained by inserting a zero in bit $d$ of $t$. Bit zero is least significant. The 30 column words are stored in the order $A_0,A_1,B_0,B_1,C_0,C_1$. Hole and join words use all 32 site bits. The matching edge code is $16d+t$.

## Clean replay

From this directory use Python 3.10+ and Lean 4.19.0. Linux, native Windows and WSL with a Windows executable are supported.

~~~sh
python -B replay.py --lean /absolute/path/to/lean
~~~

The script reads the compressed 448 rows, independently constructs matching witnesses, verifies the recorded thresholds and cap sums, then compiles both modules in a new temporary directory. The [receipt](receipt.json) binds the sources, raw input and both generated tables by SHA-256. The generated inputs occupy 369,320 bytes. A clean Windows run took 6.531 CPU seconds and 6.737 elapsed seconds, with a peak Lean working set of 302,668 KiB. An earlier unoptimized matching check was interrupted after about a minute. 

The abstract summation and matching arguments in **Sites71.sound** and **Matches71.oneMatch** use only standard logical axioms. The concrete scans use native evaluation. The printed axioms of **Matches71.noPhysical** are propext, Classical.choice, Lean.ofReduceBool and Quot.sound. **Sites71.noCompletion** is the intermediate result for given forced-site masks and a join threshold.
