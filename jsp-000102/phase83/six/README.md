# Five crossings and a split of 6+9 edits

Use the notation and coverage argument for [5+10](../nested/README.md). Any graph in this branch either occurs there or has a shortest six-edge word on its smaller shore. Indeed a shorter shore repair must have length five, and copying it with the five crossing defects gives a full repair of length at most fifteen. Equality is necessary, so the resulting split is 5+10. We may require maximum degree three on the six-edge shore. Its defect count is even, from 18 to 32. Root the nine-edge layer with the exact longer-layer generator and choose all five common edits. There is one exterior edge on the smaller layer.

Use the **global positive-loss exclusion** in [pair](../pair/README.md), independent of its subsequent 7+8 application. The exterior edge must share a horizontal square with one of the five common edges since its opposite is absent. Try all 18 other edge slots on the six horizontal squares of each common edge. Among coordinates unused by the seed, its fixed ones can come first and its free bit, if new, next. This is a common permutation fixing all seed edges. A label count for a single odd column is informational only. No profile filter is used.

Reject any actual edited edge meeting seven defects. In addition to strict shortening checks, the enumeration checks balanced switches on up to four vertices. By Loss83.tied, an edge passing through such a cut cannot meet seven defects, since one of the two equal-length minimum repairs edits it. If a layer on some axis with crossing count five has only five edits, copying gives the excluded 5+10 case. The final quotient and density checks are the same as in nested.

604,285 entries give 589,550 terminal words, including 586,958 distinct isometry classes. All 54,008,320 roles close, 33 after the second pass. Geometry, density and audit used 36.88, 846.77 and 26.54 CPU seconds. The unrestricted result for five crossings also requires the other splits and [positive vertical counts](../arms/README.md).

~~~sh
python3 -B geo.py /tmp/six83
python3 -B solve.py /tmp/six83 --two
python3 -B ../audit83.py /tmp/six83 six
~~~
