# Independent character and orbit check for facet 17

Run `python -B check.py` from this directory. Python's standard library suffices.
The program reads the five files identified by SHA-256 in [checked.json](checked.json).
It imports no generator from this or an earlier stage. A fresh run takes about one CPU second.

Fix the 302-edge facet numbered 17 in [the facet catalogue](../../phase64/census/facet302.json).
The seven direction counts in this chart are \(42,42,42,46,46,46,38\).
In the proposed A extension let \(M\) contain the 14 missing heavy edges of the opposite facet,
indexed by their lower six bits. Its six light counts have to be \(43,43,43,39,39,39\).
The audited subcase requires all fourteen addresses to have one value of at least one nonconstant
binary character \(x\mapsto a\cdot x\).

**Character test.** Fix a set \(I\) of one to four light axes. Partition the 64 addresses into the
cosets of their span. On each coset we allow every subset of the specified character half and,
for each possible size, keep the largest entry of [the physical capacity table](../../phase63/transfer/caps.txt).
Taking the maximum sum subject to fourteen holes gives an upper bound on the edges in the directions
of \(I\). A translation interchanges the two character values. The verifier tests invariance of the
capacity entries themselves under every one-bit translation and every adjacent coordinate interchange,
before caching by the number of character coordinates inside and outside \(I\). Sixty of the 63
characters fail at least one such test. For each, the receipt names a set \(I\) and its positive
integer shortfall. The only survivors have masks 59, 61 and 62. Each of their two sides contains
explicit listed configurations which pass the partition tests.

**Physical symmetries and margins.** The three distinct direction counts restrict a graph automorphism
induced by the ambient cube to \(3!3!2^7=4,608\) candidates. Direct action on the 302 unordered edges
leaves precisely six. On the [21,858 listed hole sets](../extension/root17-allowed.txt.gz) each orbit
has a single member in each of the six character sides. This gives 3,643 orbits. For every orbit
representative we independently construct all twenty partitions by triples of light directions, map
each four-dimensional cell to the canonical edge table by vertex isometries, and look up its
[conditional capacity](../../phase64/census/conditional-prices.json.gz). All 72,860 resulting sums
agree with the listed *minimum* per orbit upon taking its minimum over the twenty partitions.
Exactly 3,641 orbits have minimum zero and two have minimum one.

| Terminal index | Opposite hole mask | Character | Side |
|---|---|---:|---:|
| 261 | `0x0881421442142480` | 62 | 0 |
| 282 | `0x1804244224420281` | 61 | 0 |

For each terminal, [checked.json](checked.json) gives the fourteen literal addresses and its twenty
capacity margins in lexicographic order of the coordinate triples. The masks match the two entries
in [the terminal proof receipt](../extension/proof17.json).

**Coverage.** The 60-character separation and the full cube stabilizer enumeration start from prior
prices and the unlabelled facet representative. The orbit and margin checks start from the listed
21,858 labels. Exhaustion of all fourteen-element subsets of a 32-point side is performed upstream
in [the affine enumeration](../extension/hyperplane.py). Closure of the remaining domains, including
the two signed-formula unsatisfiability checks, is also upstream. This independent check concerns
the affine-hole subcase of this particular 302-edge facet.
