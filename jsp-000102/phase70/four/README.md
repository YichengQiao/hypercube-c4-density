# An intersection of size four

In profile A, suppose two light axes have sides containing twelve heavy holes each. **If both sides contain 246 light edges, the intersection cannot contain four heavy holes.** Combined with the separate [unbalanced-shore exclusion](../near/) at 247, the [balanced classification](../../phase69/near248/) at 248, and the [two-cut bound](../../phase69/quadrants/), the intersection must have five holes. This directory handles the 246+246 case only. It places no symmetry restriction on the original graph.

## Why two simultaneous extensions are required

Flip the two cut axes so the chosen sides are at bit 1. Name the resulting four six-cubes \(A,B,C,D\), with \(A\) opposite \(D\), and hole counts \(20,8,8,4\) respectively. In formulas below write the same capitals for their **five ordinary** edge counts. Each room has two five-cube sheets, separated by the heavy axis. The other two light axes give joins between rooms. The hypotheses for the computation are the stated light totals 246, square-freeness and the eight column sizes.

The four counts sum to 425, and the [capacity bounds](../../phase69/quarter/) give upper bounds \(112,108,108,100\). The opposite sides have \(510-246=264\) light edges, so in both heavy sheets the joined pair \(AB\) is a 132-edge six-cube and so is \(AC\). Each cut has 85 edges in all. Thus the join from \(C\) to \(D\) has size \(85-(264-A-B)=A+B-179\). The other join to \(D\) has size \(A+C-179\).

All six light columns on either positive side are at least 38. Indeed the other five sum to at most 208 by splitting the twelve holes across two prisms and taking the largest sum of their capacities. Each column is at most 44 since duplicate edges in a base slot require an incident heavy hole. The [four–eight matching theorem](../../phase69/matching/) excludes a join column of exactly 38. Hence \(A+B,A+C\ge218\), giving \(A\ge110\), \(B,C\ge106\). Each sheet of \(A\) has at least 54 edges. At least one of \(B,C\) has at least 107, as \(112+106+106+100<425\). Every individual ordinary column in an eight-hole room is at most \(16+8=24\). In \(D\) the bound is 20.

## Two geometric computations

Both use the [131/132 atlas](../../phase64/census/) whose file hashes are in boards.json. They share its completeness assumption and the earlier results specified above.

1. The primary computation matches column vectors. For each signed split of a 132-edge six-cube record the five ordinary counts in each sheet. Keep all common coordinate orders. For an eight-hole room with 107 or 108 ordinary edges its total including the 24 heavy edges is 131 or 132, so also require the two sheet counts to occur together as an ordered split of the atlas at a size-24 direction. Order the two sheets of \(A\) by total size and sort their five paired columns simultaneously. Exchange the two arms if necessary. These normalizations use only permutations, reflection of the heavy axis and exchange of the cuts. The scalar inequalities above leave 566 records.

2. Anchor one arm having at least 107 light edges at any atlas representative with any designated 24-edge direction. Its sheet order and coordinate frame are now fixed. In each sheet match its actual ordinary edges against the corresponding part of a 132-edge graph. Develop every ordered split of the 132 atlas under the 3,840 five-cube isometries. Record all attainable opposite sheets of \(A\). Keep their total at least 110. The construction gives 2,655 records. Comparing these to the scalar records for each arm of size at least 107 leaves 94, none containing a 106. The 94 acceptances allow independent alignments, a relaxation.

3. Both arms now have physical records. Match their ordered pair of \(A\) sheets **exactly**, trying every five-cube isometry and optional simultaneous heavy-sheet exchange. Transfer the second arm and its hole mask along the same map. Apply the bounds 218, 20 and 38 above. This leaves 60 distinct labelled records in the chosen frames. The counts in every record are \(111,108,108,98\). Both joins to \(D\) must have 40 edges. Four columns of \(D\) are 20 and the remaining column is 18.

The independent vertices.cpp uses a 32-bit set of incident vertices per direction, derives the signed splits from actual endpoints and traverses the translations in Gray order. It omits the 566-record input. A hypothetical 106 forces \(A=112\) and both its sheets have size 56. Against every physical record of the other arm it enumerates all column vectors from opposite sheets of 132 extensions of the two 56-edge spectra. None of 48,351 tests passes the individual upper bounds and the near-column floor 38. This second approach then joins both physical arms and obtains the identical list of 60 records, compared entry by entry.

Only \(B,C\), their holes and the required five columns of \(D\) matter for the terminal. Explicit site permutations, translations, arm swaps and simultaneous sheet exchanges reduce these data to 23 representatives. The audit checks all 60 transformations on the actual edge endpoints, hole positions and five labelled residual quotas. No assumption about equivalence of the unused \(A\) sheets is needed.

## Necessary Boolean formulas

The unknowns are the 160 ordinary edges of \(D\), its 32 possible holes \(H_x\) with sum four, and 128 joins to either arm. Forbid ordinary squares in each sheet of \(D\), doubled ordinary edges between two intact heavy sites, and every completed square using an ordinary edge in the arm and a parallel edge in \(D\). A double join at a site needs a hole there in at least one of the two rooms. The following integer deficits give short cardinality encodings.

* For a base slot \(xy\) of a column of \(D\), with sheet selections \(u,v\), charge \(1+H_x+H_y-u-v\). This is nonnegative by the double-edge exclusion. The 16 slots form a perfect matching, so total charge is \(20-e\) when the required column size is \(e\).
* For the two joins \(a,b\) at one site to an arm with hole indicator \(K_x\), charge \(1+K_x+H_x-a-b\). This is nonnegative. The total is \(32+8+4-40=4\).

Use an at-most constraint on the sum of threshold indicators of each charge. For a charge equal to the number of true literals minus one, every subset of \(k+1\) true literals implies the \(k\)-th indicator. Forbid such subsets directly when \(k\) exceeds the budget. For a join at an arm hole the charge is just the sum of three literals. Exact threshold values satisfy the implications, and actual prefix counts supply the auxiliary values for the sequential counters. Consequently any physical extension yields a satisfying assignment. This necessary relaxation leaves out all unknown joins to \(A\). Each formula has 1,276 variables and 3,068 clauses.

For a positive control, keeping just one required join at record 5 yields a real 298-edge seven-cube. control.json contains the full edge list and satisfying assignment. control.py checks all 672 squares and rejects a version with an inserted square.

## Verification and scope

Run in this directory on Linux or WSL with Python 3.10+, python-sat 1.9.dev25, GCC and G++ with C++20. The default commands compare frozen results. The optional --record generates new evidence for the corresponding step.

    python3 -B rebuild.py
    python3 -B audit.py
    python3 -B control.py
    python3 -B prove.py
    python3 -B lean.py --lean /path/to/lean

For integration use python3 -B lean.py --emit DIR. It writes Check68, FourBatch00 through FourBatch04 and Four70 with all included text files at the root of DIR. Use the pinned Lean 4.19.0 toolchain. Other imported project files are phase61/shore/compact.py, phase68/h11sat/{Check68.lean,compile.py} and the external checker proof/q6_recheck/drat-trim.c.

The primary geometry run used 5.678 CPU seconds including compilation. Independent geometry used 3.027. Glucose4 discovery plus independent C verification used 2.408 CPU seconds and 34,291 conflicts across 23 cases. The compressed proofs occupy 516,176 bytes. A read-only C replay took 1.755 CPU seconds. Fresh LRAT translation and Lean compilation used 12.517 CPU seconds and 16.285 elapsed seconds with peak Lean working set 626,388 KiB. These are individual completed calls, excluding exploratory trials.

**Lean scope.** Four70.allFullUnsat proves that for each member of Four70.cases, no assignment satisfies its full clause list. Four70.ids identifies the represented rows. The checked core is projected from the full list before the LRAT soundness theorem is applied. The [combined project](../README.md) also derives the signed formula from actual low-room edges, holes and joins in Physical70.noCompletion. Its inputs are square tests and the required counts on the nine lists of slots. The compiled reflection depends on Lean.ofReduceBool, propext, Classical.choice and Quot.sound. Geometric enumeration, chart transport and the extraction of these lists and counts from the eight-cube remain external. The separate five-hole calculation closes the other intersection size. The whole 683-edge question remains open.
