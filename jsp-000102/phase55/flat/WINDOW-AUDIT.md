# Audit of the six-dimensional price window

Here “low” refers to the earlier five-cube price table. The inclusive cutoff is 583,326,475,086,958 and C is 80,000,000,000,000. Summing the twelve five-facet costs counts the four-face costs twice, giving the six-price. Each five-facet outside the low table costs at least C, so at least five low facets are necessary.

When exactly five are low, their total price is at most 23,326,475,086,958. A least-price facet is among ten representatives, and 25,968 labelled five-cubes qualify individually. Place a least-price facet at the bottom. Try every four of the eleven remaining facets, including the opposite, and enumerate their low assignments subject to budget and exact overlap. If the opposite is selected, a known trace indexes its choices before exact comparison on the full prescribed overlap. There are eleven free physical bits with no opposite pair and four with one pair. Minimize each four-face independently, then enumerate common free bits for every remaining board, recomputing its actual price and low facets. This exclusion holds even if squares are permitted.

| Exact pattern | Joined boards | Common bit enumeration required | Qualifying outcomes |
|---|---:|---:|---:|
| Five low, no pair |530|448|0|
| Five low, one pair |1,240|1,059|0|

The program also checks the true prices, edge counts and low-pair counts of all eleven recorded representatives. Run `python3 -B window_audit.py` here under Linux or WSL. The run used 11.576 CPU seconds and 73,940 KiB peak RSS. The four- and five-face price tables come from phase18. [Program](window_audit.py) · [Receipt](window-audit.json)

In the primary zero-pair branch at most six facets are low. Fix a cheapest low facet and try all sets of four or five additional distinct normals and all sides. In the one-pair branch at most seven facets are low. Fix the cheaper facet of the unique pair and try every set of three to five singleton normals. With d singletons the available budget is the cutoff minus (10−d)C. This is positive even for d=3. Actual multiplicities are checked on the final word. In the two-or-more-pairs branch a cheapest facet among paired normals serves as anchor, and all five other normals are available for the second pair. The inclusive cutoff is represented by a strict comparison to cutoff plus one. This separate audit fully recomputes the exactly-five branches and prices each representative. The other complete subsets of the [81,472-label catalogue](../window/catalogue.json) have been reviewed on paper.
