# A 51-edge marked direction with an extremal small ordinary direction

Fix a square-free Q7, with 51 edges in coordinate 6. This directory classifies the case in which the other six coordinates have 248 edges in total and minimum 37. It also supplies a covering list when the total is 247 and the minimum is 36. Counts are for a **marked** axis, with the minimum moved to axis 5. An independent implementation compares the sets of orbits from two physical enumerations. Neither enumeration assumes every square is odd.

## Why the two prisms suffice

The other five ordinary coordinates have 211 edges. Cut on axis 5. In either Q6 the marked edges occupy 32−k sites of a Q5. Its two Q5 sheets together have at most C(k) horizontal edges, by the previously checked capacities in phase69/quarter, where for k from 0 to 13 the values are

    80 85 90 95 100 101 104 107 108 109 110 111 112 112.

The two hole counts add to 13. Only the split 6+7 permits 211 horizontal edges, and both capacities must be attained. Orient the 6-hole prism at bit 5 zero. It has 104+26=130 edges, the other 107+25=132. Within each prism use coordinates 0 to 4 followed by the old marked coordinate.

The 130-edge census in ../sixwide and ../six21 has 421 orbits containing a 26-edge axis, each unique. All come from minimum 20. The phase64/census 132-edge atlas has four orbits containing a 25-edge axis, each unique. Frame changes within either marked prism can permute the first five axes and translate by all 64 binary vectors. Fix the low prism as a representative and take all 30,720 placements of the high prism. The orbits of these graph pairs with connecting sites are now precisely the equivalences induced by the low prism's stabilizer. The low prism is identifiable from the two marked counts. The other five horizontal counts are at least 41, so the minimum axis is also identifiable.

## Matching and all completions

Two connecting sites conflict exactly when their joining edge occurs in both prisms. Independent sets of sites correspond bijectively to square-free choices. The intersection graph is bipartite. The new independent.cpp uses augmenting paths until it finds a matching too large, or finishes a maximum matching. For 37 sites the cover size is 27. The search checks that no smaller matching number occurs. When it is 27, every acceptable cover has exactly one endpoint from each matched pair. One Boolean per pair designates the odd endpoint as covered. Each intersection edge supplies an implication or, for unmatched endpoints, a forced value. Transitive closure and branching enumerate all solutions. Each returned set is also checked physically.

For 36 sites, extra.hpp adds the possibility of a size-28 minimum cover. With a size-27 matching and a size-28 cover exactly one exceptional object occurs, either an unmatched vertex in the cover or a matched edge covered at both ends. After fixing it the same Boolean implications apply to the remaining pairs. Inclusion-maximal independent sets cover all exact 36-site choices, because the final column can be thinned by one edge when necessary.

| Output | 248, minimum 37 | 247, minimum 36 |
|---|---:|---:|
| Placements tested | 12,933,120 | 12,933,120 |
| Pairs passing the matching test | 19,685 | 28,059 |
| Exact-size choices before stabilizer reduction | 20,975 | 863,857 |
| Maximal sets before stabilizer reduction | 20,975 | 110,057 |
| Orbits of maximal sets | **19,867** | **105,023** |

For minimum 36 the latter count is a covering list. After requiring a quota compatible with a 263-edge opposite pair, the count is 88,576, comprising 72,284 sets of size 36 and 16,292 of size 37. This restricted list agrees orbit by orbit with the 234,684 rows of ../near247/export.py. The unrestricted extra spectrum is (36,41,41,41,43,45). For minimum 37 the unfiltered list agrees orbit by orbit with **all** 51,276 rows of export.py.

## First enumeration

low.py uses the 2,425 initial near37.json.gz charts before LP pricing. Normalize the 6-hole side by a signed permutation of the other five directions. Subtract each ordering of (21,21,21,21,23), the high prism's spectrum, to obtain the allowed low quotas. No single direction there exceeds 16+6. The seven low masks give 5,076 physical fillings. Blocking every returned filling leaves no solution, as checked for each mask by drat-trim using low.json.gz. export.py uses the separate intersection-matching and independent-set code in ../near247 and ../../phase72/repeat. It checks 6,589,152 aligned pairs, accepts 48,164 and emits 51,276 rows. index.py checks the marked count, ordinary quotas and every square of every row before reducing by translations, axis permutations fixing 5 and sheet exchange. The odd size of the hole mask determines a unique translation putting all coordinate majorities at zero. All permutations that attain the minimum hole image are considered. Individual six-cube sheets are also canonized by trying all origins and every permutation consistent with sorted invariant axis data.

There are 36,463 single-sheet types across the two orders, or 38,558 jointly with aligned quotas. Fixing axis 5 gives 36,529 and 38,558. Distinct joined types can share a sheet. Optional anchors.cpp and grouping.cpp are exploratory tools for grouping common subgraphs, unused by either proof.

## Replay

Run from this directory under Linux/WSL with Python 3.11+ and g++ supporting C++20. The independent prism search requires only Python's standard library and the local files. Comparing the restricted lower quota list also reads ../near247/spectra.py and the 131/132 atlases.

    python3 -B independent.py --out /tmp/p248m37.txt
    python3 -B min36.py --out /tmp/p247m36-covers.txt
    python3 -B cold.py

Each output row has 19 decimal integers. The first is the 64-bit marked-hole mask. The next two groups of six 32-bit edge words are indexed by marked bit zero and one. In direction i, delete bit i from either endpoint to get the slot index. The last six numbers are the required ordinary counts. In the minimum-36 file the actual last direction can have 37 edges, in which case **one must remove one**. The two generated streams are independently locked in independent.json and min36.json.

The fuller clean run also needs gcc, python-sat 1.9.dev25 and the four generated 130-edge files u18.gz through u21.gz. The SHA-256 of each uncompressed array is compared with its own generator receipt, and the extraction must match prisms.json.gz. Omit the sources argument to use the frozen 425-row extraction. No 130-edge catalogue is needed by the first enumeration. The second search bypasses every hole chart, LP test and SAT proof of the first.

    python3 -B cold.py --full --sources ../../../.publication-work

This invocation actually ran in an empty directory using copies of the files listed in cold.json. It cost 25.827 CPU seconds, 30.701 wall seconds and at most 398,400 KiB peak child RSS. It regenerated both comparison streams, checked the 248 low-mask DRATs and matched both classifications setwise. It did not regenerate either six-cube census, the 247 low-mask DRATs or the capacity theorem. Both methods share the 132-edge atlas and the geometric split. For the second route the completeness of the two upstream six-cube catalogues is an input. No Q8 extension follows solely from either list.
