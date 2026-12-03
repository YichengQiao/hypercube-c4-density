# Two numerical tests on the 74 fixed 300-edge shores

The 74 candidates have 383 remaining edges to supply. For each fixed graph, the far shore and crossings have 576 binary variables. The fractional relaxation bounds all cube sections through dimension seven, each of the eight direction totals, and individual edges. For three- and four-dimensional near sections, local.cpp enumerates maximal opposite graphs and prices the crossings by bipartite matching. Enlarging the far graph by one edge increases the matching number by at most one, so the largest total can be achieved on a maximal graph. For five-dimensional near sections, high.cpp checks the complete 131- and 132-edge six-cube atlas to distinguish ceilings of 130, 131 or 132. The 3,337 requested sections form 436 isometry classes. All 74 linear programs give 383 and exclude zero graphs. price.py validates the recorded nonnegative dual weights with integer arithmetic. The actual solve used 28.530 single-core seconds.

In the separate calculation tops.py, both putative far sheets must admit simultaneous augmentation to 132 by adding two edges in total. This is a restriction on the far side. The sum of the two individually minimized matching numbers must be at most 45 for such an extension (removing one edge changes a matching number by at most one). The independent minima are 37 on 2 representatives, 39 on 9, 41 on 28, 43 on 32 and 45 on 3. No representative is eliminated. The pass used 7.543 single-core seconds. This test does not establish joint attainability of the two minima. The unrestricted whole-graph decision for the same 74 shores is archived in [full248](../full248/README.md).

The following Linux/WSL commands recheck the frozen numerical data. Standard Python and a C++20 compiler suffice.

~~~sh
python3 -B slices.py
python3 -B high.py
python3 -B price.py
python3 -B tops.py
~~~
