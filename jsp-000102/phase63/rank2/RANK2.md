# Seven-cube hole masks with exactly two independent periods

Consider a hypothetical square-free subgraph of the eight-cube with 683 edges and direction counts 88,85,85,85,85,85,85,85. A point in the seven-cube is a hole when its 88-direction crossing edge is missing. There are 40 holes, and every light direction has 85 selected horizontal edges in the two layers together. The stage 63 short-period lemma rules out periods of Hamming weight one or two. Here we study masks whose full group of translations has dimension two. Masks with dimension zero or one remain outside the census. A passing mask need not lift to any graph.

**Among 542,123 admissible hole-mask orbits of exact period rank two, 25,027 pass the tests through the five-dimensional partitions below.** They represent 3,833,038,720 labelled masks in the physical seven-cube. Physical equivalence allows translations and permutations of its seven coordinate axes. No general linear map was used to identify physical masks. [Census](count.json) · [Surviving orbit representatives](integer.json.gz)

### Census

For a basis a,b of a two-dimensional period space P, the three nonzero weights determine the coordinate multiplicities of the four types (aᵢ,bᵢ). Exchanging the three nonzero vectors gives all basis changes. Thus the sorted weight triple determines the coordinate-permutation orbit of P. The enumerator independently checks its image under every one of the 5,040 coordinate permutations.

| Three nonzero weights | Labelled spaces | Exact mask orbits |
|---|---:|---:|
| 3,3,4 | 315 | 137,994 |
| 3,3,6 | 70 | 31,296 |
| 3,4,5 | 420 | 178,422 |
| 3,4,7 | 35 | 17,269 |
| 3,5,6 | 105 | 47,278 |
| 4,4,4 | 105 | 50,432 |
| 4,4,6 | 70 | 31,296 |
| 4,5,5 | 105 | 48,136 |

For each P, the 40 holes select ten of its 32 cosets. If this ten-set has a further translation period v, it is the only nonzero quotient period, since four does not divide ten. Exactly 31 times 4,368 of the 64,512,240 choices have such a period. The remaining 64,376,832 give 78,861,619,200 labelled masks across the 1,225 admissible spaces. For an affine stabilizer element x↦Lx+t of the marked space, the number of invariant ten-sets is the coefficient of X¹⁰ in the product of (1+Xˡ) over cycle lengths l. To remove the higher rank sets, sum over each nonzero v fixed by L the coefficient of X⁵ for its induced permutation on the 16 unordered pairs {x,x+v}. Uniqueness of the extra period makes this subtraction exact. Burnside's lemma gives the displayed totals. Within each chart, quotient coordinates number the least physical representatives of its cosets in increasing order. [Python enumeration](count.py)

### Physical parallel sections

For each selected set of d axes, the coordinate sections partition all slots in those directions between the two layers. Their horizontal edge maxima must sum to at least 85d. At d=1 a rank-exact mask always passes. Its ten cosets cannot be a union of five pairs in the direction of any light axis, so at most four such pairs are both holes. At d=2 the quotient images of both unit vectors are distinct and nonzero. Their eight affine planes represent four physical squares each. A two-dimensional cell disjoint from the holes has horizontal ceiling four, and every other cell has ceiling at most six. Consequently at least six of the eight quotient planes must meet the holes. At d=3,4 we use the previously verified physical capacity table. [Parent table and proof](../transfer/README.md)

The labelled d=2 count was first made independently by fixing one of the ten quotient holes at zero, enumerating its other nine choices, multiplying by 32/10 and subtracting all passing rank-three masks. A separate program keeps the least representative containing zero under every affine stabilizer element and recovers its stabilizer order by direct comparisons. It verifies that the weighted d=2 populations agree in every space orbit. It then tests every three- and four-dimensional partition of every surviving physical orbit. [Independent labelled count](sections.json) · [Three- and four-section results](front.json)

### Five-dimensional pricing

For a physical five-cube cell and a nonempty subset I of its axes let U(I) bound the total horizontal count in directions I. For |I|≤4 start with the sum of the existing capacities in the disjoint I-cells. For all five directions use min(112,100+k), where k is the number of holes there. This follows from the two bounds of 56 in Q5, and from the six-cube bound of 132 after adding 32−k crossings. Until this point the only external numerical inputs are the previously verified small-cell capacities and the Q5,Q6 edge bounds. [Source discussion](../transfer/README.md)

The basic prices are improved in increasing subset size in two ways. Minimize over all disjoint splittings I=J∪K using U(J)+U(K). Also use the integer part of the sum of U(I minus {i}) over i∈I divided by |I|−1, because each counted edge appears exactly |I|−1 times. Translating the local hole mask leaves these bounds unchanged.

For the integer test let T be a proposed five-direction total. Each proper subset I of at most two coordinates then obeys T−U(complement I) ≤ t(I) ≤ U(I). These five singleton and ten pair intervals, together with the sum T, cover all 30 proper subset inequalities. The code enumerates the first three individual counts. For the remaining two it checks the intersection of their intervals after imposing their sum, along with their pair interval. It decreases T until feasible. Every real horizontal assignment gives such integer counts. This step enforces local necessary conditions.

Finally, when a local ten-hole mask has a certified horizontal maximum of at most 106, replace its price by the smaller of that ceiling and the computed price. The 119 such local orbits are taken from the separate seven-cube team's 107-threshold proof for 179 ten-hole masks with a period. The other 60 positive rows supply no extra upper bound here. [Local catalogue](local10.json) · [First price block](price10-0-12.json) · [Second block](price10-12-179.json)

| Necessary tests | Remaining orbits | Remaining labelled masks |
|---|---:|---:|
| Exact rank two, no short periods | 542,123 | 78,861,619,200 |
| Two-dimensional parallel sections | 90,678 | 13,608,898,240 |
| Through three dimensions | 90,172 | 13,549,264,960 |
| Through four dimensions | 56,588 | 8,654,376,640 |
| Basic five-cell prices | 33,187 | 5,115,671,680 |
| Basic five-cell prices plus the 119 local ceilings | 26,093 | 4,001,092,480 |
| Integer five-cell prices alone | 30,391 | 4,673,388,160 |
| Integer five-cell prices plus the 119 local ceilings | **25,027** | **3,833,038,720** |

Each compressed list has rows [space orbit index, hexadecimal quotient hole word, number of labelled masks for this fixed space]. Multiply the last field by the size of the space orbit for the total physical count. The 179 local price computations are upstream native certificates. A separate Python validator reconstructs the actual 128-bit hole masks for 24 stratified rows, recomputes their full translation groups, all 98 section tests of dimensions one through four, and all 21 five-axis partitions, using an independent five-variable feasibility recursion. These spot checks complement the full C++ enumerations. [Five-cell basic results](five.json) · [Integer results](integer.json) · [Physical spot checks](physical-audit.json)

### Replay

From this directory, with Python 3.10+, GNU C++20 and Linux or WSL, run the following commands. The physical capacity table is read from the sibling transfer directory. SHA-256 is checked before use.

```sh
python3 -B count.py
python3 -B sections.py
python3 -B front.py
python3 -B five.py
python3 -B five.py --integer
python3 -B physical_audit.py
```

The Burnside census took 0.30 CPU seconds. The full labelled two-face screen took 2.07, the canonical three/four-face screen 3.20, the two five-face passes 2.48 and 2.52, and the independent physical audit 0.57. These include compilation where applicable. Peak RSS was about 273 MiB. Regenerating the two upstream local price blocks is a separate cost.
