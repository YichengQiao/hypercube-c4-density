# Extension of a seven-cube with 52 heavy edges and 248 ordinary edges

The question in this directory concerns profile A. Suppose a cut perpendicular to an ordinary direction has a near side with 52 heavy edges and 248 ordinary edges. Its opposite side contains 36 heavy edges and 262 ordinary edges. Split the opposite side along the heavy direction. The two six-cubes have totals either 131+131 or 130+132 by the six-cube upper bound. Here we test **131+131**, without imposing any restriction on the other cuts. The initial four-chart tests are recorded separately in README.md.

## Result

**The opposite side must split as 130+132, in either order.** All 74 near charts fail in the 131+131 case. This does not exclude 130+132 or a near side with 246 or 247 ordinary edges.

| Check | Count |
|---|---:|
| Signed single-sheet trials in the first pass | 29,862,432,768 |
| Ordered spectrum pairs before matching | 39,216 |
| After the minimum-matching test | 3,072 |
| Pairs of retained labelled sheets | 788,738,696 |
| Able to supply 85 joins individually | 63,360,046 |
| Also able to supply 36 heavy edges individually | 16,240,302 |
| Nodes in the joint test | 16,240,302 |
| Unresolved pairs | 0 |

Every pairing that reached the last test failed at its first node, so the numerical exclusions do not rely on deep branching or the node limit. Nine nonoverlapping runs used 351.720 CPU seconds in total. Peak child RSS was 326,236 KiB. This includes compilation and time spent on the next chart when a batch timed out. Only fully completed chart rows count. The two-chart pilot duplicates part of this work and took a further 7.648 CPU seconds. A standalone small control run took 2.657 CPU seconds. There is no independent full 74-chart enumeration or Lean claim in these receipts. The first two original full-chart exclusions can also be obtained by the earlier branching algorithm.

## A joint matching obstruction

Each of the 74 actual 300-edge near charts has two sheets of 124 ordinary edges. Write those sheets as graphs N0,N1 on the same six-bit addresses. Let H be the set of 52 addresses with a near heavy edge. Write F0,F1 for the ordinary graphs in the far sheets. The six quotas for F0 and F1 together are obtained by subtracting the respective near quotas from 85.

The unknown side-to-side joins are sets X0,X1 of addresses. The heavy edges in the far side constitute a third set Y. Any success would require

```
X0 independent in N0 ∩ F0
X1 independent in N1 ∩ F1
Y  independent in F0 ∩ F1
|X0| + |X1| >= 85
|Y| >= 36
X0 ∩ X1 ∩ Y ∩ H = ∅
```

The independent sets avoid squares with a common ordinary edge in the two layers. The last condition avoids squares formed by heavy edges and side-to-side joins alone.

For an allowed set V of addresses and a matching M on the induced graph, put u=|V|−|M|. Every independent set I in V has size at most u. If a set of unmatched vertices is omitted from I, their number is at most u−|I|. Indeed at least one vertex of each matching edge must already be omitted. These bounds require just the disjoint edges, regardless of optimality.

Use the subscripts 0,1,2 for the unknown sets X0,X1,Y. Write s=u0+u1−85 and t=u2−36. A negative value rules out the placement. For each of the three matchings form the set R of its unmatched vertices. When s=0 for 0,1, or t=0 for 2, the corresponding independent set must include all these vertices and exactly one vertex per matching edge. Enlarge R in this zero-slack case by repeatedly forcing the mate of any neighbor of a forced vertex. This step is valid since the neighbor must be absent, and its mate must then be present. Equivalently, take the even-distance ends of alternating paths starting at unmatched vertices, from both bipartition classes.

A necessary count is

```
|H ∩ R0 ∩ R1 ∩ R2| <= s + t.
```

Every site on the left forces at least one omission. An omission from a zero-slack enlarged set is impossible. Each of the other omissions spends one unit of that set's slack. As an additional strengthening, when s=0, remove H∩R0∩R1 from the allowed Y sites before computing the matching bound for Y. If necessary one can continue imposing such forced exclusions and branching on a site currently selected in a maximum independent set for each of the three graphs and present in H. Omitting it in at least one graph covers all solutions. The node limit retains undecided inputs.

## Enumeration

The atlas and near charts are identified by SHA-256 in summary.json. The near classification and the completeness of the 131-edge atlas are inputs. Given a fixed near graph, each far sheet can independently have any of the 12,114 atlas representatives, any permutation of the six coordinates and any translation. Only ordered spectra whose complementary spectrum occurs in the atlas need be developed.

For each sheet and each compatible ordered spectrum, first lower-bound the minimum matching number on the common ordinary edges. The code takes the minimum clipped to 25. In this pass both greedy matchings and early returns at a threshold are safe since they certify disjoint edges. A pair of spectra cannot be used if these bounds sum to more than 43. In a second pass individually retain every sheet placement whose matching number plus the corresponding opposite lower bound is at most 43. The near sheet is moved to the atlas frame for these tests. Each retained far sheet is moved back to the near frame. The only deduplication is equality of the six labelled physical masks. A six-bit even vertex x is stored at index x/2 in its parity class. Its neighbor along i has index (x/2) xor ((1<<i)/2) in the other class, where division truncates to integer. This indexing describes all slots even after translations of odd parity.

Pair the two lists with complementary spectra. Test the actual matching sum for the 85 crossings, then the initial far matching bound for the 36 heavy edges. Use the joint obstruction on the remaining pairs. The logs distinguish single-sheet trials, pairs made from the retained lists, pairs passing each test, total nodes and any unclosed pairs. The number of single-sheet trials is independently reconstructed from the multiplicity of each sorted atlas spectrum and the factorials of its equal-column group sizes. The raw 74-chart 131+131 search permits repeated images from symmetries.

## Replay

```sh
python3 -B replay.py
python3 -B replay.py --full
```

Use Python 3.10+ and G++ with C++20 on Linux or WSL. The default only checks the ledger, input hashes and an independent brute-force test on all three-cube subgraphs and three site masks. The test checks the exact maximum independent size, the forced vertex set and the unmatched-site omission bound against every independent set of the induced graph. The full command rebuilds every interval in summary.json and compares all counts with the supplied receipts. The initial duplicate pilot forced-1-3.json is outside this total. No SAT solver, Lean compilation or certificate download is required. The geometric coverage, matching code and arithmetic are native checks supported by the reasoning above.
