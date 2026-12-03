# A twelve-hole side with 246 ordinary edges cannot share five holes with a thirteen-hole side

Suppose a square-free eight-cube has one column with 88 edges and seven with 85. A **hole** is a missing edge of the first column, indexed by the other seven bits. Fix one side of an ordinary coordinate with 12 holes, and one side of a different ordinary coordinate with 13 holes. If the first side has 246 ordinary edges, the two sides cannot have exactly five common holes. This excludes one intersection size in one direction profile. The existence question for unrestricted 683-edge graphs remains open.

The proof uses the [six-cube catalogue](../../phase64/census/), the [prism capacities](../../phase69/quarter/), the [far-side enumeration](../../phase70/adj/), and the [51-edge column upper bound](../column/). The code checks a finite covering argument and 1,568 unsatisfiable necessary formulas. The catalogue completeness proofs and the 51-edge column bound are separate dependencies. The default replay regenerates the 445 far records from the two catalogues. It does not reprove their completeness.

## Positions and domains

Call the common room $D$, and write $DB$ and $DC$ for the sides with 12 and 13 holes. The fourth room is $A$. Each is a pair of five-cube sheets separated by the heavy direction. In order $D,B,C,A$ the hole counts are $5,7,8,20$. Their five ordinary edge totals, also denoted by the room letters, have respective upper bounds $101,107,108,112$ and sum 425. Write $z=246-D-B$ for the number of $DB$ joins. Thus $38\le z\le41$. The other side $AC$ has 264 ordinary edges, so each heavy sheet of $AC$ attains the known six-cube maximum 132. The two $AC$ join words and horizontal sheets determine all six near quotas by subtraction from 85. A hole word of zero in position 20 of a far record means that the eight holes in $C$ are still to be chosen.

Four ordinary axes in the near side contribute at most 168. Indeed the four disjoint four-axis prisms have 12 holes in total. On a prism with $h$ holes the bound is $\min(32+4h,40+h-(h\bmod2),48)$, whose summed maximum here is 168. For room $D$ the same reasoning on two prisms with five holes gives 82. Each ordinary direction in $D$ has at most 21 edges from the 16 base slots and five holes. A slot where both heavy edges are present has capacity one, and any other slot has capacity two.

| $z$ | Far records after the four-axis test | Near records from subset capacity tests | After quota splitting | Near isometry classes |
|---|---:|---:|---:|---:|
|38|65|4,415|1,586|448|
|39|189|2,043|81|32|
|40|40|72,563|26,512|4,149|
|41|122|63,095|4,196|492|

The [near scan](../../phase69/middle/) normalizes only the five-hole word of $D$, tries every qualifying seven-hole word of $B$ in that frame and **all** distinct permutations of the five remaining quotas. The designated join coordinate need not have minimum quota. The capacity of any subset of directions is bounded by summing the capacities of its parallel cells with their actual holes. Splitting along each direction must allow two integer quota vectors consistent with these bounds. Whenever a resulting five-axis prism has 131 or 132 edges, its marked heavy column and quotas must occur in the complete catalogue. The scan's pointed lists are regenerated in the coupled branches.

For odd $z$ one may forget the special cut after the scan. Sort quotas while permuting site bits accordingly, then use translations and transpositions of adjacent equal quotas. Every resulting identification is a cube isometry preserving the designated heavy direction. The union of the 32 and 492 classes has 501 members. The formulas of [labelled.py](../../phase68/next12/labelled.py) refute them all. They allow two arbitrary sheets, fix the heavy word and demand all six quotas as lower bounds. In contrast, [two explicit near graphs](positive.json) with 298 edges attain the even cases. Their $D,B$ totals are respectively $(101,107)$ and $(99,107)$. The checker verifies all 672 squares of each seven-cube.

## Coupling the four rooms

If two rooms $X,Y$ are joined at selected sites, those sites are independent in the common graph $X\cap Y$. Each edge of any matching therefore costs one absent join. In particular, with $\nu$ the matching number,

$$
\nu(A\cap B)+\nu(C\cap D)\le43,\qquad \nu(B\cap D)\le64-z .
$$

The first bound comes from the 85 joins of the other cut. The 24 and 27 heavy edges of $C,D$ share at least 19 sites, so $\nu(A\cap B)\le24$. We use the 51-edge column bound in $DC$ for a sharper bound in the $z=40$ case. In each of its 40 far records $A=111,C=108$, and $B+D=206$. The ordinary total in $AB$ is at least 262. For the high-$B$ branch the code takes the weaker 261, giving $\nu(A\cap B)\le B-86$.

For $B=106$ or 107 the total including the 25 heavy edges is 131 or 132. There are 482 and 4 marked catalogue charts respectively. Each is developed through all $5!\,32$ signed permutations and both sheet orders. The inverse maps in [core.hpp](core.hpp) recover **every** compatible near record in the $B$ frame, so the two normalizations do not constrain their relative placement. For each $C$ heavy choice, we allow the most generous remaining matching budget over all $A$ heavy choices. These choices are enumerated by independent-set branching in the common graph of the room's two sheets. A heavy $A$ site simultaneously selected in $C$ and both $AC$ joins is forbidden.

A second lower bound uses only forced edges of $D$. Initially give each slot its capacity and each direction its capacity minus its quota as a deletion budget. A base square with sum greater than six requires a deletion in at least one of its four slots. Branch on all affordable possibilities one unit at a time. At a leaf a slot of capacity two is forced double if its direction has no remaining slack. Intersect these forced sets over the leaves. This procedure can include infeasible leaves and hence gives a valid lower graph. Matching on the lower graph gives further exclusions. In [joint.hpp](joint.hpp) test whether adding any single undecided edge would exceed a tight matching limit. Forbid completing a square, propagate saturated directional slot caps, and branch on inclusion or exclusion. **Reaching the node limit retains the input.**

For $z=38$, $B=107,D=101$. Matching tests leave 694 of the 812,034 joint records tested against $C$. The bounded search leaves 184. For $z=40$ and $B\ge106$, the corresponding matching counts are 228,285 and 7,180 respectively. We also split $D$ along each ordinary axis. The **same** split of its other four directional counts must admit the required numbers of joins both to $B$ and to $C$. For a signed half, the maximum join count is bounded above by the prism price of the join direction together with any subset of the four, minus the counts in that subset in both rooms. Test the resulting high total against the marked catalogue, lowering the join maximum until allowed. Add the two signed maxima. This further check and bounded propagation leave 2 and 704 records. [Implementation](correlate.hpp)

The [terminal encoding](cnf.py) fixes $B$, $C$, both ordinary $A$ sheets and the $AC$ joins. The remaining variables represent the two ordinary $D$ sheets, heavy $A$ edges and three join sets $P=AB,Q=CD,R=BD$. An actual graph gives $|P|+|Q|\ge85$, $|R|\ge z$, and $|Q|\ge64-k$ for the retained $CD$ matching budget $k$. Forbid all applicable squares inside and between the rooms, including the square through the four room corners at each selected $AC$ site. All 184 and 706 formulas are refuted.

## The low room with 105 edges

Here $D=101$ and each of its columns has at least $101-82=19$ edges. If both ordinary $AB$ sheets have at least 131 edges, extend the specified $A$ sheet to every signed split of every compatible high six-cube, in both rooms' common frame. The smallest possible $B$ sheet in these extensions has 52 edges, checked explicitly. The scan joins pairs with total $B=105$. There are 85,168,689 and 245,026 pairs for ordinary totals 262 and 263, and none for 264. Of those, 6,709,941 and 6,119 pass the directional test $19\le D_i\le21$. Every surviving common graph of the two $B$ sheets has a matching of size at least eight, incompatible with seven holes.

The only other way to reach at least 262 is $132+130$. Thus there are 46 $AB$ joins and 39 $DC$ joins. Try all five-hole $D$ words with the necessary capacity, all compatible directional quotas and the seven distinct $C$ graphs. The preceding slot, matching and signed-half tests leave 2,047 records. Restore every pointed near chart by signed permutations that carry its $D$ word and quotas to the specified frame. Extend either $A$ sheet to the 132-edge sheet of $AB$. This gives 295,774,301 trials. The other $B$ sheet can only use slots omitted by the fixed sheet or incident to a $B$ hole. Check its five quotas against these available slots and use those forced by equality. Matching on the forced edges leaves 236,749 trials.

[The small search](sparse.hpp) starts with all still available edges of this second $B$ sheet. Branch on an affordable deletion in an offending square. When no square remains, a matching can lose at most one unit per further deletion. Apply this to the common graph with the second $A$ sheet and the common graph of the whole room with the forced part of $D$. If necessary, branch over all ways of making one deletion in a direction with residual slack. The node limit of 128 retains 72 trials. Including these, 177 inputs proceed to the [last formula](lastcnf.py), which leaves the second $B$ sheet free and fixes the first sheet and its $AB$ join word. All 177 are refuted.

In both encodings, on a slot of capacity two each omitted edge costs one. On a slot of capacity one the selections are mutually exclusive and losing both costs one. Forward unary threshold clauses impose upper bounds on losses. Any permissible assignment extends by setting the loss bits and each threshold to their actual values. The final formulas need only be necessary conditions.

## Reproduction and limits

Use Linux or WSL with Python 3.10+, GCC/G++ and BMI2. Run from this directory. The normal commands require no SAT solver. Discovery used python-sat with CaDiCaL 1.9.5.

~~~sh
python3 -B replay.py
python3 -B replay.py --stock
python3 -B lean.py --lean /absolute/path/to/lean
python3 -B packetcheck.py
python3 -B lean.py --full --lean /absolute/path/to/lean
~~~

The first command compares the records after regeneration and verifies all four compressed DRAT families against freshly constructed formulas. The second uses the original million-bucket allocation of drat-trim for all families. The default changes only the temporary checker's initial allocation to 16,000 buckets for the last two families. The solver never supplies the physical coverage argument. The four compressed proof files occupy 10,918,008 bytes. For each recorded generation the CPU times, including C proof checking in the certificate steps, were approximately 7.61 seconds for projection, 28.74 for odd joins, 6.12 and 10.75 for the two 38 steps, 18.05 and 11.15 for high 40, and 12.39 and 2.76 for low 40. These separate measurements exclude pilots and the upstream far enumeration.

The Lean 4.19.0 generator recreates each full DIMACS instance, matches its SHA-256, and converts the stored DRAT to a compact LRAT core. [Check68.lean](../../phase68/h11sat/Check68.lean) verifies that the core is a projection of the full clauses and proves unsatisfiability of the latter. The first and last input of each family were checked together in [one batch](lean-sample.json.gz), with theorem `Five71Batch1.impossible`. Its axioms are propext, Classical.choice, Lean.ofReduceBool and Quot.sound. The sample used 3.676 CPU seconds and a peak Lean working set of 593,020 KiB. [All 196 batches](packets.json) were also generated and fingerprinted, using 28.158 CPU seconds and 181,629,378 bytes of temporary material. Generating LRAT inputs does not verify them in Lean. The optional full command would compile 196 separate eight-input theorems. It was not part of the sample run. Neither the native geometric enumeration nor the graph-to-clause argument is formalized by these batch theorems.
