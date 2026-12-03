# Six checked integer hull contradictions

For each of 06, 12, 14, 20, 24 and 35, Lean 4.19.0 verifies both Fixed64Hull.MaskXX.impossible and Fixed64Hull.MaskXX.physicalImpossible. The latter starts with a Boolean selection on physical horizontal edge numbers and has just three premises: the stated ordinary capacity rows and box bounds hold for that graph's orbit sums, and each of the two representative four-cells has its four observed translated occupancy words in the supplied finite table. The generic coordinate lemma is PhysicalHull64.project. Neither theorem assumes that the horizontal graph is translation-invariant.

Hull64.cellBound proves by induction that a signed cell price on the orbit sums equals the sum of the prices of the four translated words. An integer upper bound for each table word consequently gives four times that bound on the physical sum. For every instance Lean computes the price of every tabulated word using the actual two 32-bit slot masks, verifies the upper bounds, checks the integer multiset of weighted coefficients in the Farkas calculation, and proves that these rows and the orbit box are inconsistent. Selection bits are indexed 1 through 896, exactly as in the full physical CNFs. The slots numbered 0 to 447 pair bit 1+j with 449+j. The frame exporter uses the actual four translations 0, 15, 113 and 126. For each price-bearing slot in each of the two representative cells, Lean verifies equality of the sorted four physical slot addresses with the global orbit addresses. The pure generic permutation lemma then transfers the observed multiplicities into the Farkas variables. [General pricing theorem](Hull64.lean) · [Physical addressing and transport](PhysicalHull64.lean)

| Mask | Local word counts | Exact unit caps verifying the exported prices | Farkas gap |
|---:|---:|---:|---:|
|6|127, 13|−24,820, −16,644|876|
|12|10, 13|−2,214, −270|72|
|14|12, 20|−40, −42|4|
|20|39, 18|−2,299, −2,303|324|
|24|88, 100|−507, −876|376|
|35|1,576, 20|−2,796,579, −2,786,323|6,660|

The exported support prices may be negative. Every table is nonempty and the exporter recomputes its maximum. For case 35 the four-cell prices and ordinary inequality weights are all integers; scaling is already part of the input. The Lean check establishes the strict integer contradiction, while the separate native checker computes its numerical gap. The case theorem axiom list is propext, Lean.ofReduceBool and Quot.sound. Complete physical generation of the local optimum tables is checked by two independent native algorithms. The links from an unrestricted physical A graph with the specified heavy mask to the ordinary bounds and the membership of its two physical restrictions use those native catalogues and the counting proof in the parent directory. No single theorem here eliminates a raw square-free graph with those remaining premises discharged in Lean.

Run the following under Linux or WSL; the exporter uses the same Python/C++ setup as the parent replay. The cross-platform compiler driver accepts a host-native Lean 4.19.0 executable. When using a Windows Lean binary, invoke build.py with Windows Python.

~~~sh
python3 -B export.py
python3 -B build.py --lean /absolute/path/to/lean
~~~

The first command reconstructs and checks all exported files against the physical inputs. The second starts in a new temporary directory, compiles Farkas62, Hull64, PhysicalHull64 and all six case modules sequentially, and checks every input and axiom signature against the receipt. The nine Lean processes used a total of 10.8906 CPU seconds with a 591,732 KiB per-process peak. [Complete Lean inputs and measurements](lean.json)
