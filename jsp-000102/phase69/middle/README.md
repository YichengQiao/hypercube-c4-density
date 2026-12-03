# A 52-edge direction and 247 other edges in the seven-cube

Suppose a square-free subgraph of \(Q_7\) has 52 selected edges in a designated direction and 247 selected edges in the other six directions. There are 21 unordered directional spectra meeting the elementary projection bounds. **Nine spectra are impossible and ten have explicit square-free seven-cube witnesses.** Two spectra remain undecided in this audit:

* \((40,40,41,41,42,43)\).
* \((40,41,41,41,42,42)\).

In particular **if a square-free seven-cube has at least 52 edges in one direction and at least 41 in each of the other six, then each of those six contains exactly 41**. If any of the six contained more, one could trim the designated direction to 52 and trim the ordinary directions to the excluded spectrum \((41,41,41,41,41,42)\), preserving square-freeness. This implication makes no assumption on a second seven-cube. [All spectra, row IDs, proof references and input hashes](frontier.json.gz)

| Ordinary direction counts, in increasing order | Physical projection rows | Rows after simultaneous directional quotas | Seven-cube conclusion |
|---|---:|---:|---|
| 39 40 40 40 44 44 | 99 | 11 | Witness |
| 39 40 40 41 43 44 | 1,105 | 67 | Witness |
| 39 40 40 42 42 44 | 492 | 60 | Witness |
| 39 40 40 42 43 43 | 907 | 34 | Excluded |
| 39 40 41 41 42 44 | 2,032 | 127 | Excluded |
| 39 40 41 41 43 43 | 1,740 | 127 | Excluded |
| 39 40 41 42 42 43 | 5,017 | 355 | Witness |
| 39 40 42 42 42 42 | 701 | 97 | Witness |
| 39 41 41 41 41 44 | 158 | 83 | Excluded |
| 39 41 41 41 42 43 | 3,221 | 898 | Excluded |
| 39 41 41 42 42 42 | 4,374 | 670 | Excluded |
| 40 40 40 40 43 44 | 300 | 22 | Witness |
| 40 40 40 41 42 44 | 1,371 | 115 | Witness |
| 40 40 40 41 43 43 | 3,230 | 235 | Excluded |
| 40 40 40 42 42 43 | 1,252 | 126 | Witness |
| 40 40 41 41 41 44 | 665 | 35 | Witness |
| 40 40 41 41 42 43 | 16,228 | 1,308 | Open |
| 40 40 41 42 42 42 | 5,955 | 993 | Witness |
| 40 41 41 41 41 43 | 2,198 | 379 | Excluded |
| 40 41 41 41 42 42 | 10,281 | 1,279 | Open |
| 41 41 41 41 41 42 | 4,855 | 1,703 | Excluded |

## Application to the eight-cube

For a profile-A eight-cube with the 247+263 horizontal totals on opposite seven-facets, the first facet has 52 heavy edges and the second 36. Each ordinary column on the second facet has size 85 minus its partner on the first facet. Both seven-facets would have 299 edges. Their common-edge graph must in addition have an independent set of at least 85 addresses. The nine exclusions therefore apply to this entire branch, while the ten constructions here realize only the first facet. In particular the first facet has some ordinary column of size at most 40 and the second some ordinary column of size at least 45. The proof also gives that latter pair of inequalities for 248+262. At 246+264, the all-41 ordinary spectrum is not covered by this conclusion.

The 263 horizontal edges on the second facet must be 131 and 132 on the two six-cube layers, by the six-cube maximum 132. Trying all matchings of the six *directions* between the 22 and 7 known direction spectra gives 196 possibilities for the first facet's six column counts before applying its own local bounds. This is a preliminary relaxation: it does not enforce the 36 heavy positions of the second facet. Once the physical bounds on the first facet are imposed, the 21 spectra are exactly those obtained without the second facet.

## How the two physical reductions work

Write \(H\subseteq Q_6\) for the twelve missing vertical edges between the horizontal six-cubes. At any address edge with both endpoints outside \(H\), at most one of the two horizontal copies can be selected. If the address edge meets \(H\), both may be used. Hence each ordinary direction has at most \(32+12=44\) edges. The complete four-cube capacity table, applied to the individual four-dimensional address faces, gives at most 168 in any four directions. Give a five-dimensional address face with \(t\) holes the scalar upper bounds \(80+5t\) and \(100+t\) from doubled slots and the six-cube ceiling. The previous four/five-hole census lowers the bound to 101 for \(t=5\). For \(t\le6\) the bound \(98+t\) also applies: a 131- or 132-edge six-cube cannot have a direction of size at least 26. The resulting sum over two opposite halves is at most 208 for every five ordinary directions. It follows that the smallest ordinary direction has size at least 39. [Twelve-hole scalar bounds](../../phase68/next12/README.md) · [Four/five-hole tables and proofs](../../phase68/cuts/inputs.json) · [Six-cube census audit](../../phase64/censuscheck/README.md)

Place a least ordinary axis last. The remaining five axes have 206, 207 or 208 edges. Let \(k\) be the smaller hole count in the two five-dimensional address halves. For \(k\le3\), their combined capacity is at most \(80+5k+112-k\le204\). Thus \(k\in\{4,5,6\}\). Both sides are generated in every labelled placement prior to the following normalization. A permutation and translation of the five coordinates takes the smaller hole set to its representative. The other half remains in all labelled positions. Ties at six and six are harmless. All distinct permutations of the five marked quotas are tried. A mask must pass all 56 sums of local capacities on subsets of one to four ordinary axes, and the six bounds on subsets of five axes. The mask encoding is by the address vertex number, with the last ordinary bit separating the two halves. [Pointed enumeration](scan.cpp) · [Numerical and physical projection lemmas](../../phase68/joint/README.md)

For each of those six cuts, the second reduction asks for two *integer five-vectors* with componentwise sum equal to the required ordinary counts away from the cut axis. On each half the sum over every subset of those five coordinates is bounded by the actual capacities summed over its parallel slices. Each half's total is capped as above, including the average across its ten four-faces. When a half has seven or eight holes and its total, after restoring its vertical edges, reaches 131 or 132, its **entire ordered five-vector and marked hole word** must occur together in that six-cube catalogue. On 131 and 132 edges these domains contain 218,520 and 22,600 distinct marked possibilities. To generate the domains, choose every possible vertical axis in each stored graph, take the complement of its 32-bit direction word, and record the other five counts in their original physical order. Close pairs under translations and simultaneous coordinate permutations of their word and vector. The switch to exact catalogue membership uses only a real induced subgraph. The integer search on the two five-vectors may select different witnesses for different cuts, so its failures are valid exclusions. [Paired quotas](quota.cpp) · [Driver and input generation](quota.py)

The 66,181 normalized rows reduce to 8,724. Rows with the same ordered degrees and isometric hole masks represent the same unlabelled physical problem. Sorting the six coordinates, translating the six address bits and interchanging adjacent equal-degree coordinates generates the full stabilizer of the marked spectrum. The physical formulas use the two unrestricted horizontal layers (384 variables before cardinality auxiliaries), every horizontal square, the actual twelve vertical holes, and six lower bounds on horizontal direction counts. A satisfying assignment can be trimmed to the six exact counts. SAT witnesses are recorded as physical edge lists, and all 672 squares and all seven counts are checked directly. Every claimed impossible terminal has a DRAT accepted by an independently built C checker. The two unresolved proofs in the designated small orbits are rerun with a second solver and both close. Other search interruptions remain explicitly tagged. [Terminal and orbit replay](terminal.py) · [Two additional proofs](residual.json.gz) · [300-edge deletion control](controls.json.gz)

Among 8,724 signed rows, 5,159 are excluded by transferred physical refutations. The residual 3,565 consist of 60 rows covered by verified isolated-facet witnesses, 4 with a bounded solver returning unknown, and 3,501 with no terminal determination here. The two open spectra have 1,169 and 1,213 residual rows respectively. A spectrum with a witness may still contain unresolved hole words. The geometric census and orbit enumerations are native computation. No new Lean theorem is asserted for this phase.

## Reproduction

On Linux or WSL, run `python3 -B replay.py` to check the equality controls, match the 21 signed packets to their proof and witness orbits, and recompute the final counts. Run `python3 -B replay.py --full` to rebuild the two geometric searches, regenerate every tested CNF, and use C drat-trim to verify each archived refutation. Both modes are read-only. The full route needs Python 3.10+, GCC and a C++20 compiler with BMI2 support. Changing the verification to discovery with `--record` additionally requires PySAT.

The six geometrical and directional searches took 7.15 single-core CPU seconds in total, including compilation, and the largest compiler child used 223,288 KiB. The individual discovery and C-verification receipts plus the preliminary run and merging checks account for about 55 CPU seconds. The first terminal bank has 700 verified negative answers, 11 positive edge tables and four bounded unknowns; the second solver converts two of the latter to checked refutations. The terminal evidence archives occupy 4,247,971 bytes. One additional positive spectrum follows by deleting one edge from the earlier 300-edge construction. Code, input digests, answer counts and exact lists are supplied for independent checking.
