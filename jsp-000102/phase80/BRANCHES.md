# Thirteen full-graph feasibility trials in profile A

**All thirteen runs returned UNKNOWN.** No case was eliminated and no 683-edge graph was found. These trials concern only graphs of profile $(88,85^7)$ with a seven-dimensional facet having 51 heavy and 246 ordinary edges and minimum ordinary column count 38. The [facet calculation](facet/README.md) eliminates eleven of the previous 24 spectra independently of these SAT runs.

## Model

[branches80.py](branches80.py) rebuilds the [previous physical CNF](../phase79/branches79.py) and checks its exact base digest. Axis 0 is heavy and the chosen facet has bit 1 equal to zero. The six ordinary axes 2 through 7 are ordered by their counts in that facet. The opposite facet has 264 ordinary edges, hence 132 on each of its two six-dimensional sheets by the six-cube upper bound. The inherited predicates include the complete square constraints, exact column counts, weighted-shore inequalities normalized by the six ordinary reflections, and saturation for ordinary columns other than the unique minimum. See the [preceding model description](../phase79/README.md) and the [247-edge facet bound](../phase79/facet/README.md). These imported mathematical bounds are not re-proved by the SAT driver.

One new counter uses the 192 physical ordinary edge positions with **bits 0 and 1 both zero**. It requires at least 123 selected edges. The two heavy-bit sheets in the chosen facet have 246 ordinary edges altogether, so one has at least 123. Toggling bit 0 interchanges these sheets and preserves the facet, the counts along all directions, the saturation predicates, and the six separate weighted-shore constraints because their shores are defined by bits 2 through 7. On the opposite facet it exchanges the two equal 132 counts. Thus this normalization preserves existence separately for each sorted spectrum. The driver checks the physical bijection before encoding the threshold. The inherited binary-adder gates and comparator extend each satisfying graph by their actual evaluations.

The driver selects the previous spectra with exactly one 38 and, if the second count is 39, third count at least 41. It checks their equality to the entire pending list in [facet/ledger.json](facet/ledger.json). Each spectrum supplies 43 unit clauses.

## Results and replay

The shared base has 31,539 variables and 193,211 clauses. Each instance has 193,254 clauses. Base DIMACS SHA-256 is `db7b22632aab99cfc902bcfcc7b83dce82de7c6628af2c714c251fa103cae31a`. [branches.json](branches.json) records the full branch hashes, assumptions, outcomes and measured resource use. Linux under WSL, python-sat 1.9.dev25, CaDiCaL 1.9.5, independent fresh solvers, 24,000 requested conflicts each. The actual counts were 24,000 to 24,004 per run, totaling 312,015. Building, hashing and solving the batch took 25.953 CPU seconds and 26.066 elapsed seconds, with peak process RSS 126,744 KiB.

    python3 -B branches80.py
    python3 -B branches80.py --record

The first command independently rebuilds the branch formulas and checks the recorded units and all digests without solving. It succeeded after the batch. The second repeats the solving and **replaces** the receipt. Use a disposable copy for that command. It checks any SAT output against the physical cube by common-neighbor enumeration and stores its edge table. Negative solver answers would require separate proof verification. No negative answer or proof is claimed for this batch.
