# Direction parity on a seven-cube with a large column

Let $G\subseteq Q_7$ be square-free and contain at least 52 edges in a specified direction. Write $v_1,\ldots,v_6$ for the other direction counts and $E$ for the number of even entries, counting zero as even. Then

$$
\min_i v_i\le40,\qquad \sum_i v_i\le244+E.
$$

The all-odd bound 244 is attained. The proof uses earlier small-cube capacities and census inputs, an exhaustive geometric projection and two independently encoded sets of 546 refutations. The Lean theorem has explicit capacity and coverage hypotheses.

## Consequence for the eight-cube

Suppose a square-free 683-edge graph has one direction of size 88 and seven of size 85. Cut along one of the latter axes. If one facet has 12 missing heavy edges, it has 52 selected heavy edges and its opposite has 36. Write $H$ for the ordinary total on the first facet. The opposite facet has $510-H$ ordinary edges, with counts $85-v_i$. Some count is at least 45 and at least $H-244$ counts are odd. Totals 246, 247 and 248 require at least two, three and four odd counts, respectively, on the opposite facet.

For $H=246$, the two opposite ordinary layers both attain 132 in $Q_6$. Write $a_i,b_i$ for their counts. Their parity vectors must differ in at least two positions. This removes 29 of the 105 preliminary paired count signatures, leaving 76. A signature is the multiset of the six pairs $(a_i,b_i)$ up to simultaneous interchange of the layers. Four of the 34 sorted near spectra are eliminated. Feasibility of the others for eight-cubes remains open here.

**Limit of a matching test.** All 105 signatures are realized on the opposite facet alone, with 36 crossing edges and at least 12 holes on each side of every ordinary coordinate. These 300-edge seven-cubes are in [witnesses.json.gz](witnesses.json.gz). The crossing sites must be independent in the intersection of the layers, precisely the mixed-square condition. The search uses bipartite matching. The verifier checks actual edges and all 672 squares. Of the examples, 83 have all six splits equal to $14+14$, 21 have maximum deviation one from 14, and one has deviation two.

For a separate count keep the first atlas graph fixed, take unordered pairs of atlas indices including equal indices, and apply all $720\cdot64$ permutations and translations to the second graph. Count repeated images. Of 281,214,464 placements meeting the preliminary bounds, the 29 signatures account for 139,188,224, leaving 142,026,240. The constructive search inspected 5,995,039 placements, stopping early on success or a trial limit. The larger numbers count quota-compatible placements only.

## Reduction and coverage

A set bit of a 64-bit hole word indicates a missing heavy edge at that address. Delete heavy edges to leave 52. Each ordinary direction has 32 slots, each containing an edge in each layer. Both can be selected only if the slot touches a hole, so each column has at most 44 edges. The five columns complementary to any one have sum at most $C(k)+C(12-k)\le208$ by the [six-cube prism capacities](../../phase69/quarter/README.md), where the two sides of the cut have $k$ and $12-k$ holes. For $k=0,\ldots,12$ these capacities are

$$
80,85,90,95,100,101,104,107,108,109,110,111,112.
$$

The four-column sum is at most $4\cdot36+2\cdot12=168$ by summing the inherited four-axis bound $36+2k$ over four prisms.

If the total exceeds $244+E$, all ordinary directions are positive by the five-column bound. Lower each even quota by one. The sum is even and at least 246. The reduced quotas still obey the capacity inequalities. Hence all are at least 38 and, being odd, at least 39. As long as the sum exceeds 246 some quota is at least 41. Lower it by two and repeat. This gives an odd quota of total 246 with entries in $\{39,41,43\}$. For the minimum claim, six counts of at least 41 dominate the quota $(41,\ldots,41)$. Delete ordinary edges down to the quota before projection.

| Sorted quota | Rows after both filters | Refuted orbits |
|---|---:|---:|
| 39 39 39 43 43 43 | 4 | 1 |
| 39 39 41 41 43 43 | 515 | 34 |
| 39 41 41 41 41 43 | 2,011 | 263 |
| 41 41 41 41 41 41 | 4,799 | 248 |

Choose a minimum axis. **When all six quotas are 41, choose an unbalanced hole split if there is one.** In the all-41 branch with chosen split $6+6$ all other splits must therefore be balanced. Put the smaller side first. For $k\le3$ the two five-column prices sum to at most 204, below both required sums 205 and 207. This leaves $k=4,5,6$.

[odd.py](odd.py) specializes the [earlier scan](../../phase69/middle/scan.cpp). It enumerates the smaller hole mask up to signed permutation of its five coordinates, the larger mask in **all** relative positions, and every distinct assignment of the other five quotas. Normalization moves both masks and the direction counts together. A set of $m\le4$ directions decomposes into prisms bounded by the [price table](../../phase63/transfer/caps.txt). For $m=5$ sum its five four-column bounds and divide by four, rounding down. Apply $C(k)$ and, for seven or eight holes, test whether a 131- or 132-edge prism's mask is possible using the dense six-cube atlases. The four- and five-column estimates summed over all subsets must reach $10\cdot246$ and $5\cdot246$ respectively. Each subset must also meet its own quota.

This produces 84,896 rows for minimum 39 and 44,652 for minimum 41. The [second filter](../../phase69/middle/quota.cpp) requires an integral split of the five remaining counts across each cut satisfying both sets of subset bounds. For a prism with at least 131 edges and at most eight holes, the mask and five counts must occur together in the atlas. No 131- or 132-edge graph has an axis of size 26 or more. At seven or eight holes the distinguished axis and hole word are kept along with the other counts. Generate all joint permutations and translations by adjacent swaps and one coordinate flip. Finally [orbits.cpp](../../phase71/five/orbits.cpp) sorts quotas while moving the mask, then identifies translations and permutations within equal quota runs. [projection.json.gz](projection.json.gz) gives the resulting hole words, multiplicities and quotas.

Read a final chart backwards as an ordinary-coordinate isometry. It permutes whole columns and takes every horizontal square to a source square. If both heavy endpoints of a target slot are selected, both were selected also in the source. Each target quota is at most the corresponding original count. These are the conditions of the Lean transport theorem. They allow additional heavy edges in the source.

## Physical refutations and Lean scope

The first encoding assigns consecutive variables to both copies of each ordinary edge. Forbid all 480 horizontal squares. If both heavy endpoints are selected, forbid selecting both copies and count one loss if both copies are absent. Otherwise count absent copies separately. A forward unary tree bounds the losses by column capacity minus quota. Every legal graph meeting the quotas extends to a satisfying assignment by setting gap and threshold variables to their actual truth values. [proofs.json.gz](proofs.json.gz) stores all 546 traces, dimensions and DIMACS hashes. The C verifier checked every trace, including a second pass with the stock checker.

The second encoding orders variables by layer and uses prefix counters. Independent Glucose traces are converted to LRAT. The [physical bridge](../../phase68/h11sat/Bridge68.lean) checks every retained clause against its physical rule. Lean proves the retained formula impossible and that a legal graph meeting the quotas would satisfy every retained rule. In the full run `Holes68.Far72.allFullUnsat` refers to these retained rule sets. `Holes68.Far72.noPhysicalBoard` refutes all 546 physical boards. The four-board pilot retained the original clauses in full.

* [Odd72.lean](Odd72.lean) proves reduction to a 246 quota and transport across a chart.
* [Result72.lean](Result72.lean) proves `Odd72.exact244` conditional on `Odd72.PhysicalCover Holes68.Far72.cases` and `Odd72.CapacityInput`. [Sharp72.lean](Sharp72.lean) proves the matching physical example without these hypotheses. Its [296-edge list](sharp.json) deletes three edges from chart 9 in the [earlier balanced construction](../../phase70/balanced.json.gz).
* [Even72.lean](Even72.lean) proves `Odd72.minAtMost40` with the cover hypothesis, and `Odd72.excessNeedsEven` and `Odd72.opposite` with both hypotheses. The last lemma assumes the six pairs of counts sum to 85 individually.
* The physical cover, including the dense atlas completeness, prism prices and orbit generation, remains an external mathematical argument and finite computation. Lean does not derive the cover or capacity estimates here. The decomposition of the eight-cube and the signature counts are also outside this Lean development.

The graph-to-clause and chart transport lemmas print only `propext` and `Quot.sound`. The headline theorems print `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. Concrete LRAT and positive graph checks use compiled evaluation.

## Reproduction

Use Linux or WSL, Python 3, GCC, G++ with C++20, and a BMI2-capable x86 processor. [sources.json](sources.json) pins inputs and main scripts. [even.json](even.json) pins the parity module and driver. The first command needs no SAT package. The second needs python-sat 1.9.dev25 for deterministic counter encoding and Lean 4.19.0. The Lean path may point to a Windows executable under WSL with Windows Python.

~~~sh
python3 -B replay.py --stock
python3 -B all.py --lean /absolute/path/to/lean
~~~

To keep the generated sources choose a fresh directory and run these components.

~~~sh
python3 -B full.py /tmp/new-far72
python3 -B build.py /tmp/new-far72 --lean /absolute/path/to/lean
python3 -B even.py /tmp/new-far72 --lean /absolute/path/to/lean
~~~

With Windows Lean the two build steps run under Windows Python with Windows paths. The wrapper handles those translations. To recheck the four-board pilot use `python3 -B lean.py --lean /absolute/path/to/lean`. To regenerate the far positive search use `python3 -B control.py --search`.

The [stock native replay](native.json) took 35.477 CPU seconds and 40.073 elapsed seconds, with peak Linux child memory of 225,644 KiB. The [primary solve and check](proofs.json) took 17.875 CPU seconds. The [full Lean run](full-lean.json.gz) took 43.893 CPU seconds for generating and checking alternate proofs and 113.094 for 26 Windows Lean modules, with peak Lean memory of 1,491,180 KiB. Module 27 took another 3.172 CPU seconds. These are measured component runs starting with a clean directory. The combined wrapper was added afterwards. The [four-case pilot](pilot-lean.json.gz) took 11.364 CPU seconds. The two full proof archives contain 11,073,743 and 17,395,339 bytes.
