# Full profile A with 276 optional prefix comparisons

[Builder](whole.py) · [Digest, budgets and counters](whole.json) · [Comparison lemmas](Leader80.lean)

**UNKNOWN** in CaDiCaL 1.9.5 and Glucose 4, each requested to stop at 140,000 conflicts. Total including controls 5.144 CPU seconds, peak 65,988 KiB. The model has 15,670 variables and 55,506 clauses, 1,149,884 bytes of DIMACS. No SAT witness, UNSAT certificate or independently closed partition follows from these two runs. A complete proof size and running time cannot be inferred from this pilot.

## Coverage

1. Fix the direction with 88 edges at axis zero by permuting coordinates. The other seven counts are all 85. Permuting bits sends adjacent pairs to adjacent pairs and squares to squares. The resulting counts sum to 683.
2. Use [model.compact](../phase56/decision-a/model.py), the profile-specific implementation of the earlier phase 43 counts. Each of 1,024 unordered real edges is a distinct variable. Each of 1,792 squares contributes the disjunction of four negative literals. Each of eight disjoint lists of 128 edge bits is compressed by two- and three-input truth tables. Every table replaces equally weighted input bits by their parity at the same weight and their carry at twice the weight. This preserves their weighted sum. There is at most one remaining bit of each weight. Unit literals pin those binary words to the exact directional counts. A physical graph determines all adder outputs. Conversely, any solution projects to a graph meeting all counts and avoiding all squares.
3. Order the undirected edge pairs $(x,y)$ with $x<y$ by the Hamming weight of $x$, then by $x$ and $y$. Compare the first 48 bits with the same 48 bits after each nonidentity translation and each swap of two equally sized directions. There are 255 translations and 21 swaps. Each preserves the constraints and is its own inverse. In any orbit choose a graph with the lexicographically largest prefix. Its prefix is at least each transformed prefix. This argument does not require all the transformations to commute. Comparing a common prefix is essential. Choosing a different order for each comparison could invalidate coverage.
4. While the comparison is active, forbid 0 versus 1. On a tie require that the next comparison be active. A 1 versus 0 allows the next comparison to become inactive, and all later gates may then be inactive. A syntactically identical bit pair is always tied and can be skipped. The first position is active. Independent fresh variables extend every satisfying prefix comparison. Leader80.comparison proves the Boolean chain criterion. Leader80.cover proves the simultaneous existence claim for any stable candidate predicate, which can include membership in one orbit. The Python translation, edge indexing and physical invariance are justified here and tested outside Lean.

There is no restriction on square parities, no catalogue or saturation assumption, and no other normalization, including the prior weighted-face reflections. Full existence in profile A is equivalent to SAT of this model.

## Checks

Enumerate all 4,096 graphs on the three-cube independently of the SAT solves. Test each of its 125 ordered count profiles, including 91 realizable profiles. In dimension eight, retain the 682-edge witness's own counts and improve its prefix by seven legal moves. Fix every physical bit in the transformed positive example and check satisfiability of all gates. See checks.json for negative square controls.

~~~sh
python3 -B whole.py --emit /tmp/profileA.cnf
python3 -B whole.py --record
~~~

The first command checks both controls and the stored digest. The second repeats the limited solves and writes a new timing record, so use a disposable checkout.
